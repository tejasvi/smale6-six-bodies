/* n equations and all their derivatives as one list of operations: op 0 unknown a1 | 1 parameter a1 | 2 constant | 3 add | 4 subtract | 5 minus | 6 multiply | 7 whole number cr times a1 */
#ifndef SYSTEM_H
#define SYSTEM_H
typedef struct {
    int nodes, n;
    const int *op, *a1, *a2, *equations, *derivatives;
    const double *cr, *ci;
} System;
#endif
