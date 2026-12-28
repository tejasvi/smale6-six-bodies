"""The packing of the numbers of one solution into one long integer, word for word as it was run: 116 fields of 64 bits; numbers rounded to multiples of
2^32 in units of 2^-80, radii upwards."""
rnd=lambda v:(v+(1<<31))>>32; up=lambda v:((v+(1<<32)-1)>>32)+2
def pack(d):
    k=d['kill']; kd,cr,ci=0,0,0
    if k[0]=='g': cr,ci=int(k[1]),int(k[2]); s=max(abs(cr),abs(ci)); cr,ci=(cr<<78)//s,(ci<<78)//s
    elif k[0]=='u': kd=1
    elif k[0]=='k': kd=2+int(k[1])
    else: raise SystemExit(f'unknown kill {k[0]}')
    fl=lambda M:[int(x) for r in M for x in r]; V=fl(d['V']); Y=fl(d['Y']); assert len(V)==32 and len(Y)==64
    L=[rnd(int(v)) for v in d['cR']+d['cI']]+[rnd(v) for v in V]+[up(int(v)) for v in d['rR']+d['rI']]+[rnd(v) for v in Y]+[rnd(cr),rnd(ci)]
    if max(map(abs,L))>=1<<63: raise OverflowError
    L=[v+(1<<63) for v in L]+[kd,int(d['jn'])]; assert len(L)==116
    return int.from_bytes(b''.join(v.to_bytes(8,'little') for v in L),'little'),kd
