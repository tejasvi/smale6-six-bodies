import RC.CensusPath
import RC.Slabs.XS100
import RCB07.HOC41.P1323TubeData
import RCB07.HOC41.P1323X1RUp.Box0
import RCB07.HOC41.P1323X1RUp.Box1
import RCB07.HOC41.P1323X1RUp.Box2
import RCB07.HOC41.P1323X1RUp.Box3
import RCB07.HOC41.P1323X1RUp.Box4
import RCB07.HOC41.P1323X1RUp.Box5
import RCB07.HOC41.P1323X1RUp.Box6
import RCB07.HOC41.P1323X1RUp.Box7
import RCB07.HOC41.P1323X1RUp.Box8
import RCB07.HOC41.P1323X1RUp.Box9
import RCB07.HOC41.P1323X1RUp.Box10
import RCB07.HOC41.P1323X1RUp.Box11
import RCB07.HOC41.P1323X1RUp.Box12
import RCB07.HOC41.P1323X1RUp.Box13
import RCB07.HOC41.P1323X1RUp.Box14
import RCB07.HOC41.P1323X1RUp.Box15
import RCB07.HOC41.P1323X1RUp.Box16
import RCB07.HOC41.P1323X1RUp.Box17
import RCB07.HOC41.P1323X1RUp.Box18
import RCB07.HOC41.P1323X1RUp.Box19
import RCB07.HOC41.P1323X1RUp.Box20
import RCB07.HOC41.P1323X1RUp.Box21
import RCB07.HOC41.P1323X1RUp.Box22
import RCB07.HOC41.P1323X1RUp.Box23
import RCB07.HOC41.P1323X1RUp.Box24
import RCB07.HOC41.P1323X1RUp.Box25
import RCB07.HOC41.P1323X1RUp.Box26
import RCB07.HOC41.P1323X1RUp.Box27
import RCB07.HOC41.P1323X1RUp.Box28
import RCB07.HOC41.P1323X1RUp.Box29
import RCB07.HOC41.P1323X1RUp.Box30
import RCB07.HOC41.P1323X1RUp.Box31
import RCB07.HOC41.P1323X1RUp.Box32
import RCB07.HOC41.P1323X1RUp.Box33
import RCB07.HOC41.P1323X1RDn.Box0
import RCB07.HOC41.P1323X1RDn.Box1
import RCB07.HOC41.P1323X1RDn.Box2
import RCB07.HOC41.P1323X1RDn.Box3
import RCB07.HOC41.P1323X1RDn.Box4
import RCB07.HOC41.P1323X1RDn.Box5
import RCB07.HOC41.P1323X1RDn.Box6
import RCB07.HOC41.P1323X1RDn.Box7
import RCB07.HOC41.P1323X1RDn.Box8
import RCB07.HOC41.P1323X1RDn.Box9
import RCB07.HOC41.P1323X1RDn.Box10
import RCB07.HOC41.P1323X1RDn.Box11
import RCB07.HOC41.P1323X1RDn.Box12
import RCB07.HOC41.P1323X1RDn.Box13
import RCB07.HOC41.P1323X1RDn.Box14
import RCB07.HOC41.P1323X1RDn.Box15
import RCB07.HOC41.P1323X1RDn.Box16
import RCB07.HOC41.P1323X1RDn.Box17
import RCB07.HOC41.P1323X1RDn.Box18
import RCB07.HOC41.P1323X1RDn.Box19
import RCB07.HOC41.P1323X1RDn.Box20
import RCB07.HOC41.P1323X1RDn.Box21
import RCB07.HOC41.P1323X1RDn.Box22
import RCB07.HOC41.P1323X1RDn.Box23
import RCB07.HOC41.P1323X1RDn.Box24
import RCB07.HOC41.P1323X1RDn.Box25
import RCB07.HOC41.P1323X1RDn.Box26
import RCB07.HOC41.P1323X1RDn.Box27
import RCB07.HOC41.P1323X1RDn.Box28
import RCB07.HOC41.P1323X1RDn.Box29
import RCB07.HOC41.P1323X1RDn.Box30
import RCB07.HOC41.P1323X1RDn.Box31
import RCB07.HOC41.P1323X1RDn.Box32
import RCB07.HOC41.P1323X1RDn.Box33
import RCB07.HOC41.P1323X1RDn.Box34
import RCB07.HOC41.P1323X1RDn.Box35
import RCB07.HOC41.P1323X1RDn.Box36
import RCB07.HOC41.P1323X1RDn.Box37

/-! partc4 census path window with tubes (version 4): RCB07.HOC41.P1323X1RUp (34 boxes) joined with RCB07.HOC41.P1323X1RDn (38 boxes) -/

namespace RouteC.RCB07_HOC41_P1323X1RPathC

open RouteC C116L.E3P128 RouteC.RC_HOProg4_X1R RouteC.RC_Slabs_XS100 RouteC.RCB07_HOC41_P1323TubeData

noncomputable def bs : List HBox := [RouteC.RCB07_HOC41_P1323X1RUp.B0.b, RouteC.RCB07_HOC41_P1323X1RUp.B1.b, RouteC.RCB07_HOC41_P1323X1RUp.B2.b, RouteC.RCB07_HOC41_P1323X1RUp.B3.b, RouteC.RCB07_HOC41_P1323X1RUp.B4.b, RouteC.RCB07_HOC41_P1323X1RUp.B5.b, RouteC.RCB07_HOC41_P1323X1RUp.B6.b, RouteC.RCB07_HOC41_P1323X1RUp.B7.b, RouteC.RCB07_HOC41_P1323X1RUp.B8.b, RouteC.RCB07_HOC41_P1323X1RUp.B9.b, RouteC.RCB07_HOC41_P1323X1RUp.B10.b, RouteC.RCB07_HOC41_P1323X1RUp.B11.b, RouteC.RCB07_HOC41_P1323X1RUp.B12.b, RouteC.RCB07_HOC41_P1323X1RUp.B13.b, RouteC.RCB07_HOC41_P1323X1RUp.B14.b, RouteC.RCB07_HOC41_P1323X1RUp.B15.b, RouteC.RCB07_HOC41_P1323X1RUp.B16.b, RouteC.RCB07_HOC41_P1323X1RUp.B17.b, RouteC.RCB07_HOC41_P1323X1RUp.B18.b, RouteC.RCB07_HOC41_P1323X1RUp.B19.b, RouteC.RCB07_HOC41_P1323X1RUp.B20.b, RouteC.RCB07_HOC41_P1323X1RUp.B21.b, RouteC.RCB07_HOC41_P1323X1RUp.B22.b, RouteC.RCB07_HOC41_P1323X1RUp.B23.b, RouteC.RCB07_HOC41_P1323X1RUp.B24.b, RouteC.RCB07_HOC41_P1323X1RUp.B25.b, RouteC.RCB07_HOC41_P1323X1RUp.B26.b, RouteC.RCB07_HOC41_P1323X1RUp.B27.b, RouteC.RCB07_HOC41_P1323X1RUp.B28.b, RouteC.RCB07_HOC41_P1323X1RUp.B29.b, RouteC.RCB07_HOC41_P1323X1RUp.B30.b, RouteC.RCB07_HOC41_P1323X1RUp.B31.b, RouteC.RCB07_HOC41_P1323X1RUp.B32.b, RouteC.RCB07_HOC41_P1323X1RUp.B33.b, RouteC.RCB07_HOC41_P1323X1RDn.B0.b, RouteC.RCB07_HOC41_P1323X1RDn.B1.b, RouteC.RCB07_HOC41_P1323X1RDn.B2.b, RouteC.RCB07_HOC41_P1323X1RDn.B3.b, RouteC.RCB07_HOC41_P1323X1RDn.B4.b, RouteC.RCB07_HOC41_P1323X1RDn.B5.b, RouteC.RCB07_HOC41_P1323X1RDn.B6.b, RouteC.RCB07_HOC41_P1323X1RDn.B7.b, RouteC.RCB07_HOC41_P1323X1RDn.B8.b, RouteC.RCB07_HOC41_P1323X1RDn.B9.b, RouteC.RCB07_HOC41_P1323X1RDn.B10.b, RouteC.RCB07_HOC41_P1323X1RDn.B11.b, RouteC.RCB07_HOC41_P1323X1RDn.B12.b, RouteC.RCB07_HOC41_P1323X1RDn.B13.b, RouteC.RCB07_HOC41_P1323X1RDn.B14.b, RouteC.RCB07_HOC41_P1323X1RDn.B15.b, RouteC.RCB07_HOC41_P1323X1RDn.B16.b, RouteC.RCB07_HOC41_P1323X1RDn.B17.b, RouteC.RCB07_HOC41_P1323X1RDn.B18.b, RouteC.RCB07_HOC41_P1323X1RDn.B19.b, RouteC.RCB07_HOC41_P1323X1RDn.B20.b, RouteC.RCB07_HOC41_P1323X1RDn.B21.b, RouteC.RCB07_HOC41_P1323X1RDn.B22.b, RouteC.RCB07_HOC41_P1323X1RDn.B23.b, RouteC.RCB07_HOC41_P1323X1RDn.B24.b, RouteC.RCB07_HOC41_P1323X1RDn.B25.b, RouteC.RCB07_HOC41_P1323X1RDn.B26.b, RouteC.RCB07_HOC41_P1323X1RDn.B27.b, RouteC.RCB07_HOC41_P1323X1RDn.B28.b, RouteC.RCB07_HOC41_P1323X1RDn.B29.b, RouteC.RCB07_HOC41_P1323X1RDn.B30.b, RouteC.RCB07_HOC41_P1323X1RDn.B31.b, RouteC.RCB07_HOC41_P1323X1RDn.B32.b, RouteC.RCB07_HOC41_P1323X1RDn.B33.b, RouteC.RCB07_HOC41_P1323X1RDn.B34.b, RouteC.RCB07_HOC41_P1323X1RDn.B35.b, RouteC.RCB07_HOC41_P1323X1RDn.B36.b, RouteC.RCB07_HOC41_P1323X1RDn.B37.b]

theorem pairs_ok : chkPairsHb bs = true := by decide +kernel

theorem slab0 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B0.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B0.H XS TT 689 700 = true := by decide +kernel
theorem slab1 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B1.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B1.H XS TT 679 689 = true := by decide +kernel
theorem slab2 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B2.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B2.H XS TT 667 679 = true := by decide +kernel
theorem slab3 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B3.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B3.H XS TT 655 667 = true := by decide +kernel
theorem slab4 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B4.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B4.H XS TT 642 655 = true := by decide +kernel
theorem slab5 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B5.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B5.H XS TT 629 642 = true := by decide +kernel
theorem slab6 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B6.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B6.H XS TT 615 629 = true := by decide +kernel
theorem slab7 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B7.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B7.H XS TT 600 615 = true := by decide +kernel
theorem slab8 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B8.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B8.H XS TT 588 601 = true := by decide +kernel
theorem slab9 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B9.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B9.H XS TT 575 588 = true := by decide +kernel
theorem slab10 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B10.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B10.H XS TT 565 575 = true := by decide +kernel
theorem slab11 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B11.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B11.H XS TT 555 565 = true := by decide +kernel
theorem slab12 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B12.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B12.H XS TT 547 555 = true := by decide +kernel
theorem slab13 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B13.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B13.H XS TT 540 547 = true := by decide +kernel
theorem slab14 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B14.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B14.H XS TT 534 540 = true := by decide +kernel
theorem slab15 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B15.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B15.H XS TT 528 534 = true := by decide +kernel
theorem slab16 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B16.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B16.H XS TT 524 528 = true := by decide +kernel
theorem slab17 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B17.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B17.H XS TT 520 524 = true := by decide +kernel
theorem slab18 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B18.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B18.H XS TT 516 520 = true := by decide +kernel
theorem slab19 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B19.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B19.H XS TT 513 516 = true := by decide +kernel
theorem slab20 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B20.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B20.H XS TT 511 513 = true := by decide +kernel
theorem slab21 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B21.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B21.H XS TT 508 511 = true := by decide +kernel
theorem slab22 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B22.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B22.H XS TT 506 508 = true := by decide +kernel
theorem slab23 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B23.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B23.H XS TT 504 506 = true := by decide +kernel
theorem slab24 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B24.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B24.H XS TT 503 504 = true := by decide +kernel
theorem slab25 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B25.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B25.H XS TT 502 503 = true := by decide +kernel
theorem slab26 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B26.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B26.H XS TT 500 502 = true := by decide +kernel
theorem slab27 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B27.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B27.H XS TT 500 501 = true := by decide +kernel
theorem slab28 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B28.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B28.H XS TT 484 500 = true := by decide +kernel
theorem slab29 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B29.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B29.H XS TT 470 484 = true := by decide +kernel
theorem slab30 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B30.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B30.H XS TT 458 470 = true := by decide +kernel
theorem slab31 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B31.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B31.H XS TT 447 458 = true := by decide +kernel
theorem slab32 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B32.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B32.H XS TT 438 447 = true := by decide +kernel
theorem slab33 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RUp.B33.b 8 RouteC.RCB07_HOC41_P1323X1RUp.B33.H XS TT 430 438 = true := by decide +kernel
theorem slab34 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B0.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B0.H XS TT 422 431 = true := by decide +kernel
theorem slab35 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B1.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B1.H XS TT 413 422 = true := by decide +kernel
theorem slab36 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B2.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B2.H XS TT 402 413 = true := by decide +kernel
theorem slab37 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B3.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B3.H XS TT 399 402 = true := by decide +kernel
theorem slab38 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B4.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B4.H XS TT 396 400 = true := by decide +kernel
theorem slab39 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B5.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B5.H XS TT 392 396 = true := by decide +kernel
theorem slab40 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B6.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B6.H XS TT 388 392 = true := by decide +kernel
theorem slab41 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B7.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B7.H XS TT 383 388 = true := by decide +kernel
theorem slab42 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B8.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B8.H XS TT 377 383 = true := by decide +kernel
theorem slab43 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B9.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B9.H XS TT 371 377 = true := by decide +kernel
theorem slab44 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B10.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B10.H XS TT 363 371 = true := by decide +kernel
theorem slab45 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B11.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B11.H XS TT 354 363 = true := by decide +kernel
theorem slab46 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B12.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B12.H XS TT 344 354 = true := by decide +kernel
theorem slab47 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B13.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B13.H XS TT 333 344 = true := by decide +kernel
theorem slab48 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B14.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B14.H XS TT 319 333 = true := by decide +kernel
theorem slab49 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B15.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B15.H XS TT 304 319 = true := by decide +kernel
theorem slab50 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B16.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B16.H XS TT 300 304 = true := by decide +kernel
theorem slab51 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B17.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B17.H XS TT 294 300 = true := by decide +kernel
theorem slab52 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B18.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B18.H XS TT 289 294 = true := by decide +kernel
theorem slab53 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B19.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B19.H XS TT 282 289 = true := by decide +kernel
theorem slab54 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B20.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B20.H XS TT 274 282 = true := by decide +kernel
theorem slab55 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B21.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B21.H XS TT 266 274 = true := by decide +kernel
theorem slab56 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B22.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B22.H XS TT 255 266 = true := by decide +kernel
theorem slab57 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B23.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B23.H XS TT 244 255 = true := by decide +kernel
theorem slab58 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B24.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B24.H XS TT 230 244 = true := by decide +kernel
theorem slab59 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B25.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B25.H XS TT 215 230 = true := by decide +kernel
theorem slab60 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B26.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B26.H XS TT 199 215 = true := by decide +kernel
theorem slab61 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B27.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B27.H XS TT 182 199 = true := by decide +kernel
theorem slab62 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B28.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B28.H XS TT 161 182 = true := by decide +kernel
theorem slab63 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B29.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B29.H XS TT 138 161 = true := by decide +kernel
theorem slab64 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B30.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B30.H XS TT 110 138 = true := by decide +kernel
theorem slab65 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B31.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B31.H XS TT 99 110 = true := by decide +kernel
theorem slab66 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B32.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B32.H XS TT 87 99 = true := by decide +kernel
theorem slab67 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B33.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B33.H XS TT 73 87 = true := by decide +kernel
theorem slab68 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B34.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B34.H XS TT 57 73 = true := by decide +kernel
theorem slab69 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B35.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B35.H XS TT 39 57 = true := by decide +kernel
theorem slab70 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B36.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B36.H XS TT 17 39 = true := by decide +kernel
theorem slab71 : boxSlabs 22 RouteC.RCB07_HOC41_P1323X1RDn.B37.b 8 RouteC.RCB07_HOC41_P1323X1RDn.B37.H XS TT 0 17 = true := by decide +kernel

theorem all_ok : ∀ x ∈ bs, chkHB 22 10 5 prog outs x = true := by
  intro x hx
  simp only [bs, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B0.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B1.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B2.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B3.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B4.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B5.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B6.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B7.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B8.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B9.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B10.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B11.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B12.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B13.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B14.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B15.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B16.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B17.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B18.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B19.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B20.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B21.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B22.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B23.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B24.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B25.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B26.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B27.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B28.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B29.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B30.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B31.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B32.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RUp.B33.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B0.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B1.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B2.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B3.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B4.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B5.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B6.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B7.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B8.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B9.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B10.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B11.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B12.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B13.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B14.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B15.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B16.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B17.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B18.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B19.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B20.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B21.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B22.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B23.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B24.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B25.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B26.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B27.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B28.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B29.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B30.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B31.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B32.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B33.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B34.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B35.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B36.box_ok
  · exact RouteC.RCB07_HOC41_P1323X1RDn.B37.box_ok

theorem box_all : ∀ x ∈ bs, ∃ H jl jh, hullBox x 8 H = true ∧ satBox 1 x 8 H = true ∧ boxSlabs 22 x 8 H XS TT jl jh = true := by
  intro x hx
  simp only [bs, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B0.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B0.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B0.sat_ok, slab0⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B1.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B1.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B1.sat_ok, slab1⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B2.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B2.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B2.sat_ok, slab2⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B3.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B3.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B3.sat_ok, slab3⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B4.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B4.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B4.sat_ok, slab4⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B5.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B5.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B5.sat_ok, slab5⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B6.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B6.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B6.sat_ok, slab6⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B7.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B7.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B7.sat_ok, slab7⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B8.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B8.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B8.sat_ok, slab8⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B9.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B9.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B9.sat_ok, slab9⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B10.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B10.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B10.sat_ok, slab10⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B11.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B11.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B11.sat_ok, slab11⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B12.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B12.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B12.sat_ok, slab12⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B13.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B13.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B13.sat_ok, slab13⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B14.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B14.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B14.sat_ok, slab14⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B15.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B15.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B15.sat_ok, slab15⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B16.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B16.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B16.sat_ok, slab16⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B17.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B17.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B17.sat_ok, slab17⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B18.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B18.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B18.sat_ok, slab18⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B19.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B19.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B19.sat_ok, slab19⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B20.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B20.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B20.sat_ok, slab20⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B21.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B21.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B21.sat_ok, slab21⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B22.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B22.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B22.sat_ok, slab22⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B23.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B23.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B23.sat_ok, slab23⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B24.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B24.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B24.sat_ok, slab24⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B25.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B25.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B25.sat_ok, slab25⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B26.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B26.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B26.sat_ok, slab26⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B27.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B27.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B27.sat_ok, slab27⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B28.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B28.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B28.sat_ok, slab28⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B29.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B29.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B29.sat_ok, slab29⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B30.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B30.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B30.sat_ok, slab30⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B31.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B31.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B31.sat_ok, slab31⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B32.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B32.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B32.sat_ok, slab32⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RUp.B33.H, _, _, RouteC.RCB07_HOC41_P1323X1RUp.B33.hull_ok, RouteC.RCB07_HOC41_P1323X1RUp.B33.sat_ok, slab33⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B0.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B0.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B0.sat_ok, slab34⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B1.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B1.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B1.sat_ok, slab35⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B2.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B2.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B2.sat_ok, slab36⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B3.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B3.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B3.sat_ok, slab37⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B4.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B4.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B4.sat_ok, slab38⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B5.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B5.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B5.sat_ok, slab39⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B6.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B6.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B6.sat_ok, slab40⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B7.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B7.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B7.sat_ok, slab41⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B8.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B8.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B8.sat_ok, slab42⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B9.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B9.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B9.sat_ok, slab43⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B10.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B10.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B10.sat_ok, slab44⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B11.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B11.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B11.sat_ok, slab45⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B12.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B12.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B12.sat_ok, slab46⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B13.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B13.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B13.sat_ok, slab47⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B14.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B14.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B14.sat_ok, slab48⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B15.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B15.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B15.sat_ok, slab49⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B16.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B16.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B16.sat_ok, slab50⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B17.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B17.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B17.sat_ok, slab51⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B18.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B18.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B18.sat_ok, slab52⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B19.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B19.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B19.sat_ok, slab53⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B20.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B20.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B20.sat_ok, slab54⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B21.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B21.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B21.sat_ok, slab55⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B22.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B22.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B22.sat_ok, slab56⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B23.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B23.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B23.sat_ok, slab57⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B24.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B24.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B24.sat_ok, slab58⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B25.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B25.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B25.sat_ok, slab59⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B26.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B26.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B26.sat_ok, slab60⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B27.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B27.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B27.sat_ok, slab61⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B28.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B28.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B28.sat_ok, slab62⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B29.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B29.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B29.sat_ok, slab63⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B30.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B30.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B30.sat_ok, slab64⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B31.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B31.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B31.sat_ok, slab65⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B32.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B32.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B32.sat_ok, slab66⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B33.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B33.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B33.sat_ok, slab67⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B34.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B34.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B34.sat_ok, slab68⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B35.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B35.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B35.sat_ok, slab69⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B36.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B36.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B36.sat_ok, slab70⟩
  · exact ⟨RouteC.RCB07_HOC41_P1323X1RDn.B37.H, _, _, RouteC.RCB07_HOC41_P1323X1RDn.B37.hull_ok, RouteC.RCB07_HOC41_P1323X1RDn.B37.sat_ok, slab71⟩

/-- Every `c` of the path range has a zero in the `K`-region of a covering box, unique in its `r`-region, passing the box
saturation list, and inside the tube box of every slab containing `c`. -/
theorem window (c : ℝ) (h1 : cLoH RouteC.RCB07_HOC41_P1323X1RDn.B37.b ≤ c) (h2 : c ≤ cHiH RouteC.RCB07_HOC41_P1323X1RUp.B0.b) :
    ∃ x ∈ bs, cLoH x ≤ c ∧ c ≤ cHiH x ∧
      ∃ z : Fin 22 → ℝ, InRegion 22 x x.K c z ∧ (∀ j : Fin 22, sysF (22 + 1) prog outs j (ext 22 z c) = 0) ∧
        (∀ z' : Fin 22 → ℝ, InRegion 22 x x.r c z' → (∀ j : Fin 22, sysF (22 + 1) prog outs j (ext 22 z' c) = 0) → z' = z) ∧
        GenX1R (zc 11 z) ∧
        ∀ j, j + 1 < XS.length → val (nth 0 XS j) ≤ c → c ≤ val (nth 0 XS (j + 1)) → InHB (zr z) (nth [] TT j) := by
  obtain ⟨x, hx, hl, hh, z, hz, hs, hu, _, g1, ht⟩ := windowHbT (ns := 8) (chart := 1) (by norm_num) (by norm_num) RouteC.RCB07_HOC41_P1323X1RUp.B0.b
    [RouteC.RCB07_HOC41_P1323X1RUp.B1.b, RouteC.RCB07_HOC41_P1323X1RUp.B2.b, RouteC.RCB07_HOC41_P1323X1RUp.B3.b, RouteC.RCB07_HOC41_P1323X1RUp.B4.b, RouteC.RCB07_HOC41_P1323X1RUp.B5.b, RouteC.RCB07_HOC41_P1323X1RUp.B6.b, RouteC.RCB07_HOC41_P1323X1RUp.B7.b, RouteC.RCB07_HOC41_P1323X1RUp.B8.b, RouteC.RCB07_HOC41_P1323X1RUp.B9.b, RouteC.RCB07_HOC41_P1323X1RUp.B10.b, RouteC.RCB07_HOC41_P1323X1RUp.B11.b, RouteC.RCB07_HOC41_P1323X1RUp.B12.b, RouteC.RCB07_HOC41_P1323X1RUp.B13.b, RouteC.RCB07_HOC41_P1323X1RUp.B14.b, RouteC.RCB07_HOC41_P1323X1RUp.B15.b, RouteC.RCB07_HOC41_P1323X1RUp.B16.b, RouteC.RCB07_HOC41_P1323X1RUp.B17.b, RouteC.RCB07_HOC41_P1323X1RUp.B18.b, RouteC.RCB07_HOC41_P1323X1RUp.B19.b, RouteC.RCB07_HOC41_P1323X1RUp.B20.b, RouteC.RCB07_HOC41_P1323X1RUp.B21.b, RouteC.RCB07_HOC41_P1323X1RUp.B22.b, RouteC.RCB07_HOC41_P1323X1RUp.B23.b, RouteC.RCB07_HOC41_P1323X1RUp.B24.b, RouteC.RCB07_HOC41_P1323X1RUp.B25.b, RouteC.RCB07_HOC41_P1323X1RUp.B26.b, RouteC.RCB07_HOC41_P1323X1RUp.B27.b, RouteC.RCB07_HOC41_P1323X1RUp.B28.b, RouteC.RCB07_HOC41_P1323X1RUp.B29.b, RouteC.RCB07_HOC41_P1323X1RUp.B30.b, RouteC.RCB07_HOC41_P1323X1RUp.B31.b, RouteC.RCB07_HOC41_P1323X1RUp.B32.b, RouteC.RCB07_HOC41_P1323X1RUp.B33.b, RouteC.RCB07_HOC41_P1323X1RDn.B0.b, RouteC.RCB07_HOC41_P1323X1RDn.B1.b, RouteC.RCB07_HOC41_P1323X1RDn.B2.b, RouteC.RCB07_HOC41_P1323X1RDn.B3.b, RouteC.RCB07_HOC41_P1323X1RDn.B4.b, RouteC.RCB07_HOC41_P1323X1RDn.B5.b, RouteC.RCB07_HOC41_P1323X1RDn.B6.b, RouteC.RCB07_HOC41_P1323X1RDn.B7.b, RouteC.RCB07_HOC41_P1323X1RDn.B8.b, RouteC.RCB07_HOC41_P1323X1RDn.B9.b, RouteC.RCB07_HOC41_P1323X1RDn.B10.b, RouteC.RCB07_HOC41_P1323X1RDn.B11.b, RouteC.RCB07_HOC41_P1323X1RDn.B12.b, RouteC.RCB07_HOC41_P1323X1RDn.B13.b, RouteC.RCB07_HOC41_P1323X1RDn.B14.b, RouteC.RCB07_HOC41_P1323X1RDn.B15.b, RouteC.RCB07_HOC41_P1323X1RDn.B16.b, RouteC.RCB07_HOC41_P1323X1RDn.B17.b, RouteC.RCB07_HOC41_P1323X1RDn.B18.b, RouteC.RCB07_HOC41_P1323X1RDn.B19.b, RouteC.RCB07_HOC41_P1323X1RDn.B20.b, RouteC.RCB07_HOC41_P1323X1RDn.B21.b, RouteC.RCB07_HOC41_P1323X1RDn.B22.b, RouteC.RCB07_HOC41_P1323X1RDn.B23.b, RouteC.RCB07_HOC41_P1323X1RDn.B24.b, RouteC.RCB07_HOC41_P1323X1RDn.B25.b, RouteC.RCB07_HOC41_P1323X1RDn.B26.b, RouteC.RCB07_HOC41_P1323X1RDn.B27.b, RouteC.RCB07_HOC41_P1323X1RDn.B28.b, RouteC.RCB07_HOC41_P1323X1RDn.B29.b, RouteC.RCB07_HOC41_P1323X1RDn.B30.b, RouteC.RCB07_HOC41_P1323X1RDn.B31.b, RouteC.RCB07_HOC41_P1323X1RDn.B32.b, RouteC.RCB07_HOC41_P1323X1RDn.B33.b, RouteC.RCB07_HOC41_P1323X1RDn.B34.b, RouteC.RCB07_HOC41_P1323X1RDn.B35.b, RouteC.RCB07_HOC41_P1323X1RDn.B36.b, RouteC.RCB07_HOC41_P1323X1RDn.B37.b] all_ok (chkPairsHb_chn _ _ pairs_ok) XS_ok box_all (by norm_num) (by norm_num) c
    (by simpa using h1) h2
  exact ⟨x, hx, hl, hh, z, hz, hs, hu, g1 (by norm_num), ht⟩

def loN : Nat := 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050887782119504040416292771109749260912

def hiN : Nat := 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186826333220674821275409944553865417217540096

theorem lo_eq : cLoH RouteC.RCB07_HOC41_P1323X1RDn.B37.b = val loN := by
  rw [cLoH_eq _ (by decide +kernel)]
  congr 1 <;> decide +kernel

theorem hi_eq : cHiH RouteC.RCB07_HOC41_P1323X1RUp.B0.b = val hiN := by
  rw [cHiH_eq]
  congr 1 <;> decide +kernel

theorem path_ok : PathOK XS (val loN) (val hiN) TT := fun c h1 h2 => by
  obtain ⟨_, _, _, _, z, _, hs, _, hg, ht⟩ := window c (by rw [lo_eq]; exact h1) (by rw [hi_eq]; exact h2)
  exact ⟨z, hs, hg, ht⟩

#print axioms window
#print axioms path_ok

end RouteC.RCB07_HOC41_P1323X1RPathC
