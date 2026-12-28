"""the linear programs of SciPy (HiGHS) with one thread"""
import scipy.optimize._linprog_highs as _m
if not getattr(_m,'_one_thread',False):
    _w=_m._highs_wrapper
    def _highs_wrapper(c,indptr,indices,data,lhs,rhs,lb,ub,integrality,options): return _w(c,indptr,indices,data,lhs,rhs,lb,ub,integrality,dict(options,threads=1))
    _m._highs_wrapper=_highs_wrapper; _m._one_thread=True
