// main.cpp - the command line of content_sums.
//
//   content_sums FILE.olean [FILE.olean ..]        one line a file:  FILE, sum of the content, sum of the statements, load address, constants, theorems, definitions, marks,
//                                                module names inside private names and inside the marks of bound variables
//   content_sums --list LIST [THREADS]             LIST: one line a file, NAME <TAB> PATH; the lines come out in the order of LIST, with NAME in the first column
//
// A file that cannot be read gives the line  NAME <TAB> NOT READ <TAB> reason.  Exit code: 0 all read, 1 some not read, 2 wrong call.
#include "content_sums.hpp"

#include <atomic>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <string>
#include <thread>
#include <vector>

#include <pthread.h>

namespace {

struct Item { std::string name, path, line; bool bad = false; };

bool load(const std::string& path, std::vector<uint64_t>& room, size_t& size) {
    std::FILE* f = std::fopen(path.c_str(), "rb");
    if (!f) return false;
    std::fseek(f, 0, SEEK_END);
    const long n = std::ftell(f);
    std::rewind(f);
    if (n < 0) { std::fclose(f); return false; }
    size = size_t(n);
    if (room.capacity() > (size_t(256) << 17) && room.capacity() > size / 2) std::vector<uint64_t>().swap(room);
    if (room.size() < size / 8 + 1) room.resize(size / 8 + 1);
    const bool good = std::fread(room.data(), 1, size, f) == size;
    std::fclose(f);
    return good;
}

void one(Item& i) {
    static thread_local std::vector<uint64_t> room;      // kept from file to file
    size_t size = 0;
    content_sums::Sums s;
    std::string why = load(i.path, room, size) ? content_sums::sums(reinterpret_cast<const uint8_t*>(room.data()), size, s) : "the file is not there or cannot be read";
    if (!why.empty()) { i.line = i.name + "\tNOT READ\t" + why; i.bad = true; return; }
    char a[32];
    std::snprintf(a, sizeof a, "%llx", static_cast<unsigned long long>(s.address));
    i.line = i.name + "\t" + s.content + "\t" + s.statements + "\t" + a + "\t" + std::to_string(s.constants) + "\t" + std::to_string(s.theorems) + "\t" + std::to_string(s.definitions) + "\t" + s.flags + "\t" + s.modules;
}

}  // namespace

int main(int argc, char** argv) {
    std::vector<Item> items;
    size_t threads = 1;
    if (argc >= 3 && !std::strcmp(argv[1], "--list")) {
        std::ifstream in(argv[2]);
        for (std::string l; std::getline(in, l);) {
            if (l.empty()) continue;
            const size_t t = l.find('\t');
            if (t == std::string::npos) { std::fprintf(stderr, "a line without a TAB: %s\n", l.c_str()); return 2; }
            items.push_back({l.substr(0, t), l.substr(t + 1, l.find('\t', t + 1) - t - 1), "", false});
        }
        if (argc > 3) threads = size_t(std::max(1, std::atoi(argv[3])));
    } else {
        for (int i = 1; i < argc; i++) items.push_back({argv[i], argv[i], "", false});
    }
    if (items.empty()) { std::fprintf(stderr, "call: content_sums FILE.olean .. | --list LIST [THREADS]\n"); return 2; }
    // a definition may name another one, and that one the next, thousands of steps deep: threads with much room for the stack (it is taken only when it is used)
#if defined(__GLIBC__)
    pthread_attr_t room;
    if (!pthread_attr_init(&room) && !pthread_attr_setstacksize(&room, size_t(4) << 30)) pthread_setattr_default_np(&room);
#endif
    std::atomic<size_t> next(0);
    std::vector<std::thread> pool;
    for (size_t t = 0; t < threads; t++) pool.emplace_back([&] { for (size_t i; (i = next++) < items.size();) one(items[i]); });
    for (std::thread& t : pool) t.join();
    bool bad = false;
    for (const Item& i : items) { std::puts(i.line.c_str()); bad |= i.bad; }
    return bad;
}
