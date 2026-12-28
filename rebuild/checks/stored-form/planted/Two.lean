import One

theorem uses_one : twice 2 = 2 + 2 := twice_two.trans two_add_two.symm

#print axioms uses_one
