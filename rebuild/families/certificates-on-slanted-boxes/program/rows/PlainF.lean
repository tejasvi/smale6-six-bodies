-- the operations and outputs of the Lean module MixHoTM.PlainF: the plain coordinates of a solution
def prog : List Ins := [.var 4, .var 5, .var 6, .var 7, .var 8, .mul 0 2, .mul 1 3, .mul 1 4, .mul 0 7]
def out : List Nat := [0, 1, 5, 6, 8]
