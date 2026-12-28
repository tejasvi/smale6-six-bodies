import os as os_; HERE_ = os_.path.dirname(os_.path.abspath(__file__))
import importlib.util
import numpy as np
stat={}
def load(ch):
    s=importlib.util.spec_from_file_location('r',HERE_ + '/rows/rows_k%s_v1.py'%ch); o=importlib.util.module_from_spec(s); s.loader.exec_module(o); return o
def nw(R,x,p):
    F=lambda x:np.array(R.rows(list(x),p),complex)
    for k in range(40):
        M=np.zeros((10,10),complex)
        for j in range(10):
            h=1e-6*(1+abs(x[j])); a=x.copy(); a[j]+=h; b=x.copy(); b[j]-=h; M[:,j]=(F(a)-F(b))/(2*h)
        d=np.linalg.solve(M,-F(x)); x=x+d
        if np.abs(d).max()<1e-13*(1+np.abs(x).max()): break
    return x,np.abs(F(x)).max()
