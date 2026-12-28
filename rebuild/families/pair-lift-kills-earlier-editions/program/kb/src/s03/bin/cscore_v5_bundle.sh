#!/bin/bash
# runs the compiled core; CORE_LOADER = another loader and its libraries, when the core has to use the C library that the python program uses
exec ${CORE_LOADER:-} "$(cd "$(dirname "$0")" && pwd)/cscore_v5" "$@"
