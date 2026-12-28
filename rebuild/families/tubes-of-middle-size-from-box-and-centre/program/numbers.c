/* numbers.c: reads records (struct In) from standard input and writes for each one a flag (int64, 1 = computed) and its numbers (struct Out) to standard output. */
#include "certificate.h"
int main(void) {
  start(); static In r; static Out o;
  while (fread(&r, sizeof r, 1, stdin) == 1) {
    int64_t ok = numbers(&r, &o); if (!ok) memset(&o, 0, sizeof o);
    fwrite(&ok, sizeof ok, 1, stdout); fwrite(&o, sizeof o, 1, stdout); fflush(stdout); }
  return 0; }
