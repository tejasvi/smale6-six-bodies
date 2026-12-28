"""equations.py: the ten equations of the end chart, as numbers and as trees.

Parameters w, rho1, rho2; unknowns mu, a, b, e01, A, beta, R02, R03, R12, R13.  The masses are 1, rho1, rho2 and rho3 = rho1 (1 + w^3) / rho2; near w = 0
two pairs of the bodies come together while all ten unknowns stay bounded.  rows and jacobian are the equations multiplied out and their derivatives, term
by term in the order in which the published numbers were computed (the order decides the last digits); tree is the same as the reader in Lean has it."""
import numpy as np

SC = 2 ** 80                    # the scale of all whole numbers


def rows(Y, P):
    mu, a, b, e01, A, beta, R02, R03, R12, R13 = Y
    w, rho1, rho2 = P
    return np.array([
        -a**2*w**4 - e01*rho1*w**3 + mu**2 + rho1,
        A**3*e01**2 - 1,
        -A**3*a**4*w**2 + 2*A**3*a**2*b**2*w**2 - 2*A**3*a**2*e01*rho1*w - 2*A**3*a**2*rho1*w - A**3*b**4*w**2 + 2*A**3*b**2*e01*rho1*w
            + 2*A**3*b**2*rho1*w - A**3*e01**2*rho1**2 - 2*A**3*e01*rho1**2 - A**3*rho1**2 + 3*A**2*a**4*beta*w**4 - 6*A**2*a**2*b**2*beta*w**4
            + 6*A**2*a**2*beta*e01*rho1*w**3 + 6*A**2*a**2*beta*rho1*w**3 + 3*A**2*b**4*beta*w**4 - 6*A**2*b**2*beta*e01*rho1*w**3
            - 6*A**2*b**2*beta*rho1*w**3 + 3*A**2*beta*e01**2*rho1**2*w**2 + 6*A**2*beta*e01*rho1**2*w**2 + 3*A**2*beta*rho1**2*w**2
            - 3*A*a**4*beta**2*w**6 + 6*A*a**2*b**2*beta**2*w**6 - 6*A*a**2*beta**2*e01*rho1*w**5 - 6*A*a**2*beta**2*rho1*w**5 - 3*A*b**4*beta**2*w**6
            + 6*A*b**2*beta**2*e01*rho1*w**5 + 6*A*b**2*beta**2*rho1*w**5 - 3*A*beta**2*e01**2*rho1**2*w**4 - 6*A*beta**2*e01*rho1**2*w**4
            - 3*A*beta**2*rho1**2*w**4 + a**4*beta**3*w**8 - 2*a**2*b**2*beta**3*w**8 + 2*a**2*beta**3*e01*rho1*w**7 + 2*a**2*beta**3*rho1*w**7
            + b**4*beta**3*w**8 - 2*b**2*beta**3*e01*rho1*w**7 - 2*b**2*beta**3*rho1*w**7 + beta**3*e01**2*rho1**2*w**6 + 2*beta**3*e01*rho1**2*w**6
            + beta**3*rho1**2*w**6 - rho1**2*w**6 - 2*rho1**2*w**3 - rho1**2,
        R02**3*a**2*b**2*w**8 - 2*R02**3*a**2*b*mu*w**6 + R02**3*a**2*mu**2*w**4 + 2*R02**3*a*b**2*mu*w**6 - 4*R02**3*a*b*mu**2*w**4
            + 2*R02**3*a*b*rho2*w**4 + 2*R02**3*a*mu**3*w**2 - 2*R02**3*a*mu*rho2*w**2 + R02**3*b**2*mu**2*w**4 - 2*R02**3*b*mu**3*w**2
            + 2*R02**3*b*mu*rho2*w**2 + R02**3*mu**4 - 2*R02**3*mu**2*rho2 + R02**3*rho2**2 - rho2**2,
        R03**3*a**2*b**2*rho2**2*w**8 + 2*R03**3*a**2*b*mu*rho2**2*w**6 + R03**3*a**2*mu**2*rho2**2*w**4 + 2*R03**3*a*b**2*mu*rho2**2*w**6
            + 4*R03**3*a*b*mu**2*rho2**2*w**4 - 2*R03**3*a*b*rho1*rho2*w**7 - 2*R03**3*a*b*rho1*rho2*w**4 + 2*R03**3*a*mu**3*rho2**2*w**2
            - 2*R03**3*a*mu*rho1*rho2*w**5 - 2*R03**3*a*mu*rho1*rho2*w**2 + R03**3*b**2*mu**2*rho2**2*w**4 + 2*R03**3*b*mu**3*rho2**2*w**2
            - 2*R03**3*b*mu*rho1*rho2*w**5 - 2*R03**3*b*mu*rho1*rho2*w**2 + R03**3*mu**4*rho2**2 - 2*R03**3*mu**2*rho1*rho2*w**3
            - 2*R03**3*mu**2*rho1*rho2 + R03**3*rho1**2*w**6 + 2*R03**3*rho1**2*w**3 + R03**3*rho1**2 - rho1**2*w**6 - 2*rho1**2*w**3 - rho1**2,
        R12**3*a**2*b**2*w**8 - 2*R12**3*a**2*b*mu*w**6 + R12**3*a**2*mu**2*w**4 - 2*R12**3*a*b**2*mu*w**6 + 4*R12**3*a*b*mu**2*w**4
            - 2*R12**3*a*b*rho1*rho2*w**4 - 2*R12**3*a*mu**3*w**2 + 2*R12**3*a*mu*rho1*rho2*w**2 + R12**3*b**2*mu**2*w**4 - 2*R12**3*b*mu**3*w**2
            + 2*R12**3*b*mu*rho1*rho2*w**2 + R12**3*mu**4 - 2*R12**3*mu**2*rho1*rho2 + R12**3*rho1**2*rho2**2 - rho1**2*rho2**2,
        R13**3*a**2*b**2*rho2**2*w**8 + 2*R13**3*a**2*b*mu*rho2**2*w**6 + R13**3*a**2*mu**2*rho2**2*w**4 - 2*R13**3*a*b**2*mu*rho2**2*w**6
            - 4*R13**3*a*b*mu**2*rho2**2*w**4 + 2*R13**3*a*b*rho1**2*rho2*w**7 + 2*R13**3*a*b*rho1**2*rho2*w**4 - 2*R13**3*a*mu**3*rho2**2*w**2
            + 2*R13**3*a*mu*rho1**2*rho2*w**5 + 2*R13**3*a*mu*rho1**2*rho2*w**2 + R13**3*b**2*mu**2*rho2**2*w**4 + 2*R13**3*b*mu**3*rho2**2*w**2
            - 2*R13**3*b*mu*rho1**2*rho2*w**5 - 2*R13**3*b*mu*rho1**2*rho2*w**2 + R13**3*mu**4*rho2**2 - 2*R13**3*mu**2*rho1**2*rho2*w**3
            - 2*R13**3*mu**2*rho1**2*rho2 + R13**3*rho1**4*w**6 + 2*R13**3*rho1**4*w**3 + R13**3*rho1**4 - rho1**4*w**6 - 2*rho1**4*w**3 - rho1**4,
        2*A*a - R02*b*w**2 + R02*mu + R03*b*w**2 + R03*mu + R12*b*w**2 - R12*mu - R13*b*w**2 - R13*mu,
        A*a + A*b + R02*a*w**2 - R02*b*w**2 + 2*R02*mu + R03*b*w**2 + R03*mu - R12*a*w**2 + R12*mu - b*beta*w**2 - beta*mu,
        A*a - A*b - R02*b*w**2 + R02*mu + R03*a*w**2 + R03*b*w**2 + 2*R03*mu - R13*a*w**2 + R13*mu + b*beta*w**2 - beta*mu], dtype=complex)


def jacobian(Y, P):
    mu, a, b, e01, A, beta, R02, R03, R12, R13 = Y
    w, rho1, rho2 = P
    return np.array([
        [2*mu, -2*a*w**4, 0, -rho1*w**3, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 2*A**3*e01, 3*A**2*e01**2, 0, 0, 0, 0, 0],
        [0, -4*A**3*a**3*w**2 + 4*A**3*a*b**2*w**2 - 4*A**3*a*e01*rho1*w - 4*A**3*a*rho1*w + 12*A**2*a**3*beta*w**4 - 12*A**2*a*b**2*beta*w**4
                + 12*A**2*a*beta*e01*rho1*w**3 + 12*A**2*a*beta*rho1*w**3 - 12*A*a**3*beta**2*w**6 + 12*A*a*b**2*beta**2*w**6
                - 12*A*a*beta**2*e01*rho1*w**5 - 12*A*a*beta**2*rho1*w**5 + 4*a**3*beta**3*w**8 - 4*a*b**2*beta**3*w**8 + 4*a*beta**3*e01*rho1*w**7
                + 4*a*beta**3*rho1*w**7, 4*A**3*a**2*b*w**2 - 4*A**3*b**3*w**2 + 4*A**3*b*e01*rho1*w + 4*A**3*b*rho1*w - 12*A**2*a**2*b*beta*w**4 + 12*A**2*b**3*beta*w**4
                - 12*A**2*b*beta*e01*rho1*w**3 - 12*A**2*b*beta*rho1*w**3 + 12*A*a**2*b*beta**2*w**6 - 12*A*b**3*beta**2*w**6
                + 12*A*b*beta**2*e01*rho1*w**5 + 12*A*b*beta**2*rho1*w**5 - 4*a**2*b*beta**3*w**8 + 4*b**3*beta**3*w**8 - 4*b*beta**3*e01*rho1*w**7
                - 4*b*beta**3*rho1*w**7, -2*A**3*a**2*rho1*w + 2*A**3*b**2*rho1*w - 2*A**3*e01*rho1**2 - 2*A**3*rho1**2 + 6*A**2*a**2*beta*rho1*w**3 - 6*A**2*b**2*beta*rho1*w**3
                + 6*A**2*beta*e01*rho1**2*w**2 + 6*A**2*beta*rho1**2*w**2 - 6*A*a**2*beta**2*rho1*w**5 + 6*A*b**2*beta**2*rho1*w**5
                - 6*A*beta**2*e01*rho1**2*w**4 - 6*A*beta**2*rho1**2*w**4 + 2*a**2*beta**3*rho1*w**7 - 2*b**2*beta**3*rho1*w**7
                + 2*beta**3*e01*rho1**2*w**6 + 2*beta**3*rho1**2*w**6, -3*A**2*a**4*w**2 + 6*A**2*a**2*b**2*w**2 - 6*A**2*a**2*e01*rho1*w - 6*A**2*a**2*rho1*w - 3*A**2*b**4*w**2 + 6*A**2*b**2*e01*rho1*w
                + 6*A**2*b**2*rho1*w - 3*A**2*e01**2*rho1**2 - 6*A**2*e01*rho1**2 - 3*A**2*rho1**2 + 6*A*a**4*beta*w**4 - 12*A*a**2*b**2*beta*w**4
                + 12*A*a**2*beta*e01*rho1*w**3 + 12*A*a**2*beta*rho1*w**3 + 6*A*b**4*beta*w**4 - 12*A*b**2*beta*e01*rho1*w**3 - 12*A*b**2*beta*rho1*w**3
                + 6*A*beta*e01**2*rho1**2*w**2 + 12*A*beta*e01*rho1**2*w**2 + 6*A*beta*rho1**2*w**2 - 3*a**4*beta**2*w**6 + 6*a**2*b**2*beta**2*w**6
                - 6*a**2*beta**2*e01*rho1*w**5 - 6*a**2*beta**2*rho1*w**5 - 3*b**4*beta**2*w**6 + 6*b**2*beta**2*e01*rho1*w**5 + 6*b**2*beta**2*rho1*w**5
                - 3*beta**2*e01**2*rho1**2*w**4 - 6*beta**2*e01*rho1**2*w**4 - 3*beta**2*rho1**2*w**4, 3*A**2*a**4*w**4 - 6*A**2*a**2*b**2*w**4 + 6*A**2*a**2*e01*rho1*w**3 + 6*A**2*a**2*rho1*w**3 + 3*A**2*b**4*w**4
                - 6*A**2*b**2*e01*rho1*w**3 - 6*A**2*b**2*rho1*w**3 + 3*A**2*e01**2*rho1**2*w**2 + 6*A**2*e01*rho1**2*w**2 + 3*A**2*rho1**2*w**2
                - 6*A*a**4*beta*w**6 + 12*A*a**2*b**2*beta*w**6 - 12*A*a**2*beta*e01*rho1*w**5 - 12*A*a**2*beta*rho1*w**5 - 6*A*b**4*beta*w**6
                + 12*A*b**2*beta*e01*rho1*w**5 + 12*A*b**2*beta*rho1*w**5 - 6*A*beta*e01**2*rho1**2*w**4 - 12*A*beta*e01*rho1**2*w**4
                - 6*A*beta*rho1**2*w**4 + 3*a**4*beta**2*w**8 - 6*a**2*b**2*beta**2*w**8 + 6*a**2*beta**2*e01*rho1*w**7 + 6*a**2*beta**2*rho1*w**7
                + 3*b**4*beta**2*w**8 - 6*b**2*beta**2*e01*rho1*w**7 - 6*b**2*beta**2*rho1*w**7 + 3*beta**2*e01**2*rho1**2*w**6
                + 6*beta**2*e01*rho1**2*w**6 + 3*beta**2*rho1**2*w**6, 0, 0, 0, 0],
        [-2*R02**3*a**2*b*w**6 + 2*R02**3*a**2*mu*w**4 + 2*R02**3*a*b**2*w**6 - 8*R02**3*a*b*mu*w**4 + 6*R02**3*a*mu**2*w**2 - 2*R02**3*a*rho2*w**2
                + 2*R02**3*b**2*mu*w**4 - 6*R02**3*b*mu**2*w**2 + 2*R02**3*b*rho2*w**2 + 4*R02**3*mu**3 - 4*R02**3*mu*rho2, 2*R02**3*a*b**2*w**8 - 4*R02**3*a*b*mu*w**6 + 2*R02**3*a*mu**2*w**4 + 2*R02**3*b**2*mu*w**6 - 4*R02**3*b*mu**2*w**4 + 2*R02**3*b*rho2*w**4
                + 2*R02**3*mu**3*w**2 - 2*R02**3*mu*rho2*w**2, 2*R02**3*a**2*b*w**8 - 2*R02**3*a**2*mu*w**6 + 4*R02**3*a*b*mu*w**6 - 4*R02**3*a*mu**2*w**4 + 2*R02**3*a*rho2*w**4 + 2*R02**3*b*mu**2*w**4
                - 2*R02**3*mu**3*w**2 + 2*R02**3*mu*rho2*w**2, 0, 0, 0, 3*R02**2*a**2*b**2*w**8 - 6*R02**2*a**2*b*mu*w**6 + 3*R02**2*a**2*mu**2*w**4 + 6*R02**2*a*b**2*mu*w**6 - 12*R02**2*a*b*mu**2*w**4
                + 6*R02**2*a*b*rho2*w**4 + 6*R02**2*a*mu**3*w**2 - 6*R02**2*a*mu*rho2*w**2 + 3*R02**2*b**2*mu**2*w**4 - 6*R02**2*b*mu**3*w**2
                + 6*R02**2*b*mu*rho2*w**2 + 3*R02**2*mu**4 - 6*R02**2*mu**2*rho2 + 3*R02**2*rho2**2, 0, 0, 0],
        [2*R03**3*a**2*b*rho2**2*w**6 + 2*R03**3*a**2*mu*rho2**2*w**4 + 2*R03**3*a*b**2*rho2**2*w**6 + 8*R03**3*a*b*mu*rho2**2*w**4
                + 6*R03**3*a*mu**2*rho2**2*w**2 - 2*R03**3*a*rho1*rho2*w**5 - 2*R03**3*a*rho1*rho2*w**2 + 2*R03**3*b**2*mu*rho2**2*w**4
                + 6*R03**3*b*mu**2*rho2**2*w**2 - 2*R03**3*b*rho1*rho2*w**5 - 2*R03**3*b*rho1*rho2*w**2 + 4*R03**3*mu**3*rho2**2
                - 4*R03**3*mu*rho1*rho2*w**3 - 4*R03**3*mu*rho1*rho2, 2*R03**3*a*b**2*rho2**2*w**8 + 4*R03**3*a*b*mu*rho2**2*w**6 + 2*R03**3*a*mu**2*rho2**2*w**4 + 2*R03**3*b**2*mu*rho2**2*w**6
                + 4*R03**3*b*mu**2*rho2**2*w**4 - 2*R03**3*b*rho1*rho2*w**7 - 2*R03**3*b*rho1*rho2*w**4 + 2*R03**3*mu**3*rho2**2*w**2
                - 2*R03**3*mu*rho1*rho2*w**5 - 2*R03**3*mu*rho1*rho2*w**2, 2*R03**3*a**2*b*rho2**2*w**8 + 2*R03**3*a**2*mu*rho2**2*w**6 + 4*R03**3*a*b*mu*rho2**2*w**6 + 4*R03**3*a*mu**2*rho2**2*w**4
                - 2*R03**3*a*rho1*rho2*w**7 - 2*R03**3*a*rho1*rho2*w**4 + 2*R03**3*b*mu**2*rho2**2*w**4 + 2*R03**3*mu**3*rho2**2*w**2
                - 2*R03**3*mu*rho1*rho2*w**5 - 2*R03**3*mu*rho1*rho2*w**2, 0, 0, 0, 0, 3*R03**2*a**2*b**2*rho2**2*w**8 + 6*R03**2*a**2*b*mu*rho2**2*w**6 + 3*R03**2*a**2*mu**2*rho2**2*w**4 + 6*R03**2*a*b**2*mu*rho2**2*w**6
                + 12*R03**2*a*b*mu**2*rho2**2*w**4 - 6*R03**2*a*b*rho1*rho2*w**7 - 6*R03**2*a*b*rho1*rho2*w**4 + 6*R03**2*a*mu**3*rho2**2*w**2
                - 6*R03**2*a*mu*rho1*rho2*w**5 - 6*R03**2*a*mu*rho1*rho2*w**2 + 3*R03**2*b**2*mu**2*rho2**2*w**4 + 6*R03**2*b*mu**3*rho2**2*w**2
                - 6*R03**2*b*mu*rho1*rho2*w**5 - 6*R03**2*b*mu*rho1*rho2*w**2 + 3*R03**2*mu**4*rho2**2 - 6*R03**2*mu**2*rho1*rho2*w**3
                - 6*R03**2*mu**2*rho1*rho2 + 3*R03**2*rho1**2*w**6 + 6*R03**2*rho1**2*w**3 + 3*R03**2*rho1**2, 0, 0],
        [-2*R12**3*a**2*b*w**6 + 2*R12**3*a**2*mu*w**4 - 2*R12**3*a*b**2*w**6 + 8*R12**3*a*b*mu*w**4 - 6*R12**3*a*mu**2*w**2
                + 2*R12**3*a*rho1*rho2*w**2 + 2*R12**3*b**2*mu*w**4 - 6*R12**3*b*mu**2*w**2 + 2*R12**3*b*rho1*rho2*w**2 + 4*R12**3*mu**3
                - 4*R12**3*mu*rho1*rho2, 2*R12**3*a*b**2*w**8 - 4*R12**3*a*b*mu*w**6 + 2*R12**3*a*mu**2*w**4 - 2*R12**3*b**2*mu*w**6 + 4*R12**3*b*mu**2*w**4
                - 2*R12**3*b*rho1*rho2*w**4 - 2*R12**3*mu**3*w**2 + 2*R12**3*mu*rho1*rho2*w**2, 2*R12**3*a**2*b*w**8 - 2*R12**3*a**2*mu*w**6 - 4*R12**3*a*b*mu*w**6 + 4*R12**3*a*mu**2*w**4 - 2*R12**3*a*rho1*rho2*w**4
                + 2*R12**3*b*mu**2*w**4 - 2*R12**3*mu**3*w**2 + 2*R12**3*mu*rho1*rho2*w**2, 0, 0, 0, 0, 0, 3*R12**2*a**2*b**2*w**8 - 6*R12**2*a**2*b*mu*w**6 + 3*R12**2*a**2*mu**2*w**4 - 6*R12**2*a*b**2*mu*w**6 + 12*R12**2*a*b*mu**2*w**4
                - 6*R12**2*a*b*rho1*rho2*w**4 - 6*R12**2*a*mu**3*w**2 + 6*R12**2*a*mu*rho1*rho2*w**2 + 3*R12**2*b**2*mu**2*w**4 - 6*R12**2*b*mu**3*w**2
                + 6*R12**2*b*mu*rho1*rho2*w**2 + 3*R12**2*mu**4 - 6*R12**2*mu**2*rho1*rho2 + 3*R12**2*rho1**2*rho2**2, 0],
        [2*R13**3*a**2*b*rho2**2*w**6 + 2*R13**3*a**2*mu*rho2**2*w**4 - 2*R13**3*a*b**2*rho2**2*w**6 - 8*R13**3*a*b*mu*rho2**2*w**4
                - 6*R13**3*a*mu**2*rho2**2*w**2 + 2*R13**3*a*rho1**2*rho2*w**5 + 2*R13**3*a*rho1**2*rho2*w**2 + 2*R13**3*b**2*mu*rho2**2*w**4
                + 6*R13**3*b*mu**2*rho2**2*w**2 - 2*R13**3*b*rho1**2*rho2*w**5 - 2*R13**3*b*rho1**2*rho2*w**2 + 4*R13**3*mu**3*rho2**2
                - 4*R13**3*mu*rho1**2*rho2*w**3 - 4*R13**3*mu*rho1**2*rho2, 2*R13**3*a*b**2*rho2**2*w**8 + 4*R13**3*a*b*mu*rho2**2*w**6 + 2*R13**3*a*mu**2*rho2**2*w**4 - 2*R13**3*b**2*mu*rho2**2*w**6
                - 4*R13**3*b*mu**2*rho2**2*w**4 + 2*R13**3*b*rho1**2*rho2*w**7 + 2*R13**3*b*rho1**2*rho2*w**4 - 2*R13**3*mu**3*rho2**2*w**2
                + 2*R13**3*mu*rho1**2*rho2*w**5 + 2*R13**3*mu*rho1**2*rho2*w**2, 2*R13**3*a**2*b*rho2**2*w**8 + 2*R13**3*a**2*mu*rho2**2*w**6 - 4*R13**3*a*b*mu*rho2**2*w**6 - 4*R13**3*a*mu**2*rho2**2*w**4
                + 2*R13**3*a*rho1**2*rho2*w**7 + 2*R13**3*a*rho1**2*rho2*w**4 + 2*R13**3*b*mu**2*rho2**2*w**4 + 2*R13**3*mu**3*rho2**2*w**2
                - 2*R13**3*mu*rho1**2*rho2*w**5 - 2*R13**3*mu*rho1**2*rho2*w**2, 0, 0, 0, 0, 0, 0, 3*R13**2*a**2*b**2*rho2**2*w**8 + 6*R13**2*a**2*b*mu*rho2**2*w**6 + 3*R13**2*a**2*mu**2*rho2**2*w**4 - 6*R13**2*a*b**2*mu*rho2**2*w**6
                - 12*R13**2*a*b*mu**2*rho2**2*w**4 + 6*R13**2*a*b*rho1**2*rho2*w**7 + 6*R13**2*a*b*rho1**2*rho2*w**4 - 6*R13**2*a*mu**3*rho2**2*w**2
                + 6*R13**2*a*mu*rho1**2*rho2*w**5 + 6*R13**2*a*mu*rho1**2*rho2*w**2 + 3*R13**2*b**2*mu**2*rho2**2*w**4 + 6*R13**2*b*mu**3*rho2**2*w**2
                - 6*R13**2*b*mu*rho1**2*rho2*w**5 - 6*R13**2*b*mu*rho1**2*rho2*w**2 + 3*R13**2*mu**4*rho2**2 - 6*R13**2*mu**2*rho1**2*rho2*w**3
                - 6*R13**2*mu**2*rho1**2*rho2 + 3*R13**2*rho1**4*w**6 + 6*R13**2*rho1**4*w**3 + 3*R13**2*rho1**4],
        [R02 + R03 - R12 - R13, 2*A, -R02*w**2 + R03*w**2 + R12*w**2 - R13*w**2, 0, 2*a, 0, -b*w**2 + mu, b*w**2 + mu, b*w**2 - mu, -b*w**2 - mu],
        [2*R02 + R03 + R12 - beta, A + R02*w**2 - R12*w**2, A - R02*w**2 + R03*w**2 - beta*w**2, 0, a + b, -b*w**2 - mu, a*w**2 - b*w**2 + 2*mu, b*w**2 + mu, -a*w**2 + mu, 0],
        [R02 + 2*R03 + R13 - beta, A + R03*w**2 - R13*w**2, -A - R02*w**2 + R03*w**2 + beta*w**2, 0, a - b, b*w**2 - mu, -b*w**2 + mu, a*w**2 + b*w**2 + 2*mu, 0, -a*w**2 + mu]], dtype=complex)


# ------------------------------------------------------------------ trees: ('cst', re, im), ('var', i), (operation, tree[, tree])
def cst(re, im=0):
    return ('cst', re, im)


def var(i):
    return ('var', i)


def add(a, b):
    return ('add', a, b)


def sub(a, b):
    return ('sub', a, b)


def mul(a, b):
    return ('mul', a, b)


def neg(a):
    return ('neg', a)


def tree():
    one, two = cst(SC), cst(2 * SC)
    w, r1, r2 = var(0), var(1), var(2)
    mu, a, b, e01, A, beta, R02, R03, R12, R13 = [var(3 + j) for j in range(10)]

    def sq(x):
        return mul(x, x)

    def cube(x):
        return mul(mul(x, x), x)
    w2 = mul(w, w)
    w3 = mul(w2, w)
    w4 = mul(w2, w2)
    W3 = add(one, w3)
    m0, m1 = add(mu, mul(w2, a)), sub(mu, mul(w2, a))
    m2, m3 = add(neg(mu), mul(w2, b)), sub(neg(mu), mul(w2, b))
    B = add(neg(A), mul(w2, beta))
    Q = add(mul(r1, add(one, e01)), mul(w, sub(mul(a, a), mul(b, b))))
    T02 = add(r2, mul(m0, m2))
    T03 = add(mul(r1, W3), mul(r2, mul(m0, m3)))
    T12 = add(mul(r1, r2), mul(m1, m2))
    T13 = add(mul(sq(r1), W3), mul(r2, mul(m1, m3)))
    return [add(sub(mul(mu, mu), mul(w4, mul(a, a))), mul(r1, sub(one, mul(w3, e01)))),
            sub(mul(cube(A), sq(e01)), one),
            sub(mul(cube(B), sq(Q)), mul(sq(r1), sq(W3))),
            sub(mul(cube(R02), sq(T02)), sq(r2)),
            sub(mul(cube(R03), sq(T03)), sq(mul(r1, W3))),
            sub(mul(cube(R12), sq(T12)), sq(mul(r1, r2))),
            sub(mul(cube(R13), sq(T13)), sq(mul(sq(r1), W3))),
            add(add(mul(two, mul(A, a)), mul(m2, sub(R12, R02))), mul(m3, sub(R13, R03))),
            add(sub(add(mul(R02, sub(m0, m2)), mul(m1, R12)), mul(m3, R03)), sub(sub(mul(a, A), mul(b, B)), mul(mu, beta))),
            add(sub(add(mul(R03, sub(m0, m3)), mul(m1, R13)), mul(m2, R02)), sub(add(mul(a, A), mul(b, B)), mul(mu, beta)))]


def lean(e):
    """a tree as it is written in the files"""
    if e[0] == 'cst':
        return '(.cst (%d) (%d))' % (e[1], e[2])
    if e[0] == 'var':
        return '(.var %d)' % e[1]
    return '(.%s %s)' % (e[0], ' '.join(lean(x) for x in e[1:]))
