-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.Roll
public import ShearStability.Numbers.Cert.Modes

/-!
# The certificate for three coupled modes
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxC

open Row

noncomputable def certB10 : Form :=
  .cons 0 0 (cons 0 0 (cons 716921475942 0 (cons 0 0 (cons 0 13456190262 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 44147402499 (cons 0 0 (cons 46510574444 0 nil)))) <|
  .cons 0 3 (cons 296572530681 0 (cons 0 0 (cons 764988515213 0 (cons 0 0 (cons 0 343649501385 nil))))) <|
  .cons 0 4 (cons 1754435871 0 (cons 0 0 (cons 0 656537098 (cons 0 0 (cons 0 210611032 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 892221521 (cons 0 0 (cons 1770906887 0 nil)))) <|
  .cons 0 6 (cons 7212493161 0 (cons 0 0 (cons 1139351928 0 (cons 0 0 (cons 0 10505201265 nil))))) <|
  .cons 0 7 (cons 0 0 (cons 9470301576 0 (cons 0 0 (cons 0 15071483909 nil)))) <|
  .cons 0 8 (cons 5911840705 0 (cons 0 0 (cons 11722745132 0 (cons 0 0 (cons 0 16161680757 nil))))) <|
  .cons 0 9 (cons 0 0 (cons 20672623902 0 (cons 0 0 (cons 0 24403711829 nil)))) <|
  .cons 0 10 (cons 0 0 (cons 9052841586 0 (cons 0 0 (cons 0 10492516548 nil)))) <|
  .cons 0 11 (cons 4465584317 0 (cons 0 0 (cons 0 2811196928 (cons 0 0 (cons 0 7564866532 nil))))) <|
  .cons 0 12 (cons 0 0 (cons 0 2676630616 (cons 0 0 (cons 2030120410 0 nil)))) <|
  .cons 0 13 (cons 49251347 0 (cons 0 0 (cons 0 2402966176 (cons 0 0 (cons 2936642204 0 nil))))) <|
  .cons 0 14 (cons 0 0 (cons 1506065847 0 (cons 0 0 (cons 0 1785454432 nil)))) <|
  .cons 0 15 (cons 0 348555266 (cons 0 0 (cons 2483991476 0 (cons 0 0 (cons 0 2664065810 nil))))) <|
  .cons 0 16 (cons 0 1510783591 (cons 0 0 (cons 1597374298 0 (cons 0 0 (cons 0 1798457075 nil))))) <|
  .cons 0 17 (cons 0 0 (cons 0 4082052207 (cons 0 0 (cons 5634970957 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 716921475942 0 (cons 0 0 (cons 0 13456190262 nil)))) <|
  .cons 1 2 (cons 0 296572530681 (cons 0 0 (cons 0 764988515213 (cons 0 0 (cons 343649501385 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 44147402499 (cons 0 0 (cons 46510574444 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 892221521 0 (cons 0 0 (cons 0 1770906887 nil)))) <|
  .cons 1 5 (cons 1754435871 0 (cons 0 0 (cons 0 656537098 (cons 0 0 (cons 0 210611032 nil))))) <|
  .cons 1 6 (cons 0 0 (cons 0 9470301576 (cons 0 0 (cons 15071483909 0 nil)))) <|
  .cons 1 7 (cons 7212493161 0 (cons 0 0 (cons 1139351928 0 (cons 0 0 (cons 0 10505201265 nil))))) <|
  .cons 1 8 (cons 0 0 (cons 0 20672623902 (cons 0 0 (cons 24403711829 0 nil)))) <|
  .cons 1 9 (cons 5911840705 0 (cons 0 0 (cons 11722745132 0 (cons 0 0 (cons 0 16161680757 nil))))) <|
  .cons 1 10 (cons 0 4465584317 (cons 0 0 (cons 2811196928 0 (cons 0 0 (cons 7564866532 0 nil))))) <|
  .cons 1 11 (cons 0 0 (cons 9052841586 0 (cons 0 0 (cons 0 10492516548 nil)))) <|
  .cons 1 12 (cons 0 49251347 (cons 0 0 (cons 2402966176 0 (cons 0 0 (cons 0 2936642204 nil))))) <|
  .cons 1 13 (cons 0 0 (cons 0 2676630616 (cons 0 0 (cons 2030120410 0 nil)))) <|
  .cons 1 14 (cons 348555266 0 (cons 0 0 (cons 0 2483991476 (cons 0 0 (cons 2664065810 0 nil))))) <|
  .cons 1 15 (cons 0 0 (cons 1506065847 0 (cons 0 0 (cons 0 1785454432 nil)))) <|
  .cons 1 16 (cons 0 0 (cons 4082052207 0 (cons 0 0 (cons 0 5634970957 nil)))) <|
  .cons 1 17 (cons 0 1510783591 (cons 0 0 (cons 1597374298 0 (cons 0 0 (cons 0 1798457075 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 416795174960 0 (cons 0 0 (cons 0 129637329904 nil)))) <|
  .cons 2 4 (cons 3742554150 0 (cons 0 0 (cons 0 17115501783 (cons 0 0 (cons 16005378531 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 1255378758 0 (cons 0 0 (cons 0 1908659113 nil)))) <|
  .cons 2 6 (cons 142113182 0 (cons 0 0 (cons 0 8815110439 (cons 0 0 (cons 6370949874 0 nil))))) <|
  .cons 2 7 (cons 0 0 (cons 0 3850566892 (cons 0 0 (cons 4127723462 0 nil)))) <|
  .cons 2 8 (cons 0 442983286 (cons 0 0 (cons 0 3287705204 (cons 0 0 (cons 3508676904 0 nil))))) <|
  .cons 2 9 (cons 0 0 (cons 0 13325144416 (cons 0 0 (cons 14110011247 0 nil)))) <|
  .cons 2 10 (cons 0 0 (cons 0 4659931362 (cons 0 0 (cons 1058930028 0 nil)))) <|
  .cons 2 11 (cons 2590711733 0 (cons 0 0 (cons 0 10347008853 (cons 0 0 (cons 7788596993 0 nil))))) <|
  .cons 2 12 (cons 0 0 (cons 0 1320515659 (cons 0 0 (cons 1854623558 0 nil)))) <|
  .cons 2 13 (cons 828542287 0 (cons 0 0 (cons 0 1200767644 (cons 0 0 (cons 731631936 0 nil))))) <|
  .cons 2 14 (cons 0 0 (cons 80525063 0 (cons 0 0 (cons 0 423187611 nil)))) <|
  .cons 2 15 (cons 263348493 0 (cons 0 0 (cons 0 830920848 (cons 0 0 (cons 696920498 0 nil))))) <|
  .cons 2 16 (cons 2148616354 0 (cons 0 0 (cons 0 12129608650 (cons 0 0 (cons 11679411674 0 nil))))) <|
  .cons 2 17 (cons 0 0 (cons 98925530 0 (cons 0 0 (cons 1187587939 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 416795174960 0 (cons 0 0 (cons 0 129637329904 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 0 1255378758 (cons 0 0 (cons 1908659113 0 nil)))) <|
  .cons 3 5 (cons 3742554150 0 (cons 0 0 (cons 0 17115501783 (cons 0 0 (cons 16005378531 0 nil))))) <|
  .cons 3 6 (cons 0 0 (cons 3850566892 0 (cons 0 0 (cons 0 4127723462 nil)))) <|
  .cons 3 7 (cons 142113182 0 (cons 0 0 (cons 0 8815110439 (cons 0 0 (cons 6370949874 0 nil))))) <|
  .cons 3 8 (cons 0 0 (cons 13325144416 0 (cons 0 0 (cons 0 14110011247 nil)))) <|
  .cons 3 9 (cons 0 442983286 (cons 0 0 (cons 0 3287705204 (cons 0 0 (cons 3508676904 0 nil))))) <|
  .cons 3 10 (cons 0 2590711733 (cons 0 0 (cons 10347008853 0 (cons 0 0 (cons 0 7788596993 nil))))) <|
  .cons 3 11 (cons 0 0 (cons 0 4659931362 (cons 0 0 (cons 1058930028 0 nil)))) <|
  .cons 3 12 (cons 0 828542287 (cons 0 0 (cons 1200767644 0 (cons 0 0 (cons 0 731631936 nil))))) <|
  .cons 3 13 (cons 0 0 (cons 0 1320515659 (cons 0 0 (cons 1854623558 0 nil)))) <|
  .cons 3 14 (cons 0 263348493 (cons 0 0 (cons 830920848 0 (cons 0 0 (cons 0 696920498 nil))))) <|
  .cons 3 15 (cons 0 0 (cons 80525063 0 (cons 0 0 (cons 0 423187611 nil)))) <|
  .cons 3 16 (cons 0 0 (cons 0 98925530 (cons 0 0 (cons 0 1187587939 nil)))) <|
  .cons 3 17 (cons 2148616354 0 (cons 0 0 (cons 0 12129608650 (cons 0 0 (cons 11679411674 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 158662524105 0 (cons 0 0 (cons 0 85572214105 nil)))) <|
  .cons 4 6 (cons 0 0 (cons 0 43370825418 (cons 0 0 (cons 36964834963 0 nil)))) <|
  .cons 4 7 (cons 0 6165062776 (cons 0 0 (cons 46757973257 0 (cons 0 0 (cons 0 49333578773 nil))))) <|
  .cons 4 8 (cons 0 0 (cons 0 131363453003 (cons 0 0 (cons 158006942520 0 nil)))) <|
  .cons 4 9 (cons 0 2083822755 (cons 0 0 (cons 0 22076802628 (cons 0 0 (cons 25717807177 0 nil))))) <|
  .cons 4 10 (cons 0 7186274522 (cons 0 0 (cons 20045711915 0 (cons 0 0 (cons 0 25449656183 nil))))) <|
  .cons 4 11 (cons 0 0 (cons 19241537540 0 (cons 0 0 (cons 0 27872581365 nil)))) <|
  .cons 4 12 (cons 16715571582 0 (cons 0 0 (cons 0 54576737972 (cons 0 0 (cons 43812241822 0 nil))))) <|
  .cons 4 13 (cons 0 0 (cons 0 6501583352 (cons 0 0 (cons 8573723316 0 nil)))) <|
  .cons 4 14 (cons 9167337034 0 (cons 0 0 (cons 0 31155459740 (cons 0 0 (cons 20144747564 0 nil))))) <|
  .cons 4 15 (cons 0 0 (cons 0 14088034173 (cons 0 0 (cons 17182676054 0 nil)))) <|
  .cons 4 16 (cons 0 0 (cons 0 13857729115 (cons 0 0 (cons 22561630132 0 nil)))) <|
  .cons 4 17 (cons 0 19150606411 (cons 0 0 (cons 65867707347 0 (cons 0 0 (cons 0 46284163482 nil))))) <|
  .cons 5 5 (cons 0 0 (cons 158662524105 0 (cons 0 0 (cons 0 85572214105 nil)))) <|
  .cons 5 6 (cons 6165062776 0 (cons 0 0 (cons 0 46757973257 (cons 0 0 (cons 49333578773 0 nil))))) <|
  .cons 5 7 (cons 0 0 (cons 0 43370825418 (cons 0 0 (cons 36964834963 0 nil)))) <|
  .cons 5 8 (cons 2083822755 0 (cons 0 0 (cons 22076802628 0 (cons 0 0 (cons 0 25717807177 nil))))) <|
  .cons 5 9 (cons 0 0 (cons 0 131363453003 (cons 0 0 (cons 158006942520 0 nil)))) <|
  .cons 5 10 (cons 0 0 (cons 0 19241537540 (cons 0 0 (cons 27872581365 0 nil)))) <|
  .cons 5 11 (cons 0 7186274522 (cons 0 0 (cons 20045711915 0 (cons 0 0 (cons 0 25449656183 nil))))) <|
  .cons 5 12 (cons 0 0 (cons 6501583352 0 (cons 0 0 (cons 0 8573723316 nil)))) <|
  .cons 5 13 (cons 16715571582 0 (cons 0 0 (cons 0 54576737972 (cons 0 0 (cons 43812241822 0 nil))))) <|
  .cons 5 14 (cons 0 0 (cons 14088034173 0 (cons 0 0 (cons 0 17182676054 nil)))) <|
  .cons 5 15 (cons 9167337034 0 (cons 0 0 (cons 0 31155459740 (cons 0 0 (cons 20144747564 0 nil))))) <|
  .cons 5 16 (cons 19150606411 0 (cons 0 0 (cons 0 65867707347 (cons 0 0 (cons 46284163482 0 nil))))) <|
  .cons 5 17 (cons 0 0 (cons 0 13857729115 (cons 0 0 (cons 22561630132 0 nil)))) <|
  .cons 6 6 (cons 0 0 (cons 195870537615 0 (cons 0 0 (cons 55086425946 0 nil)))) <|
  .cons 6 8 (cons 0 0 (cons 0 193077632152 (cons 0 0 (cons 201315999882 0 nil)))) <|
  .cons 6 9 (cons 66519959186 0 (cons 0 0 (cons 245100201061 0 (cons 0 0 (cons 0 44907972497 nil))))) <|
  .cons 6 10 (cons 110430871861 0 (cons 0 0 (cons 723758029900 0 (cons 0 0 (cons 0 215495655315 nil))))) <|
  .cons 6 11 (cons 0 0 (cons 0 34899595823 (cons 0 0 (cons 26820902074 0 nil)))) <|
  .cons 6 12 (cons 0 8902592006 (cons 0 0 (cons 51225654524 0 (cons 0 0 (cons 0 45940172971 nil))))) <|
  .cons 6 13 (cons 0 0 (cons 0 7432277859 (cons 0 0 (cons 7565556669 0 nil)))) <|
  .cons 6 14 (cons 0 8023864013 (cons 0 0 (cons 0 6379292425 (cons 0 0 (cons 19237094326 0 nil))))) <|
  .cons 6 15 (cons 0 0 (cons 54936747 0 (cons 0 0 (cons 0 662544386 nil)))) <|
  .cons 6 16 (cons 0 0 (cons 4099726558 0 (cons 0 0 (cons 0 12469422411 nil)))) <|
  .cons 6 17 (cons 7011161624 0 (cons 0 0 (cons 0 18700749824 (cons 0 0 (cons 9920336489 0 nil))))) <|
  .cons 7 7 (cons 0 0 (cons 195870537615 0 (cons 0 0 (cons 55086425946 0 nil)))) <|
  .cons 7 8 (cons 0 66519959186 (cons 0 0 (cons 0 245100201061 (cons 0 0 (cons 44907972497 0 nil))))) <|
  .cons 7 9 (cons 0 0 (cons 0 193077632152 (cons 0 0 (cons 201315999882 0 nil)))) <|
  .cons 7 10 (cons 0 0 (cons 34899595823 0 (cons 0 0 (cons 0 26820902074 nil)))) <|
  .cons 7 11 (cons 110430871861 0 (cons 0 0 (cons 723758029900 0 (cons 0 0 (cons 0 215495655315 nil))))) <|
  .cons 7 12 (cons 0 0 (cons 7432277859 0 (cons 0 0 (cons 0 7565556669 nil)))) <|
  .cons 7 13 (cons 0 8902592006 (cons 0 0 (cons 51225654524 0 (cons 0 0 (cons 0 45940172971 nil))))) <|
  .cons 7 14 (cons 0 0 (cons 0 54936747 (cons 0 0 (cons 662544386 0 nil)))) <|
  .cons 7 15 (cons 0 8023864013 (cons 0 0 (cons 0 6379292425 (cons 0 0 (cons 19237094326 0 nil))))) <|
  .cons 7 16 (cons 0 7011161624 (cons 0 0 (cons 18700749824 0 (cons 0 0 (cons 0 9920336489 nil))))) <|
  .cons 7 17 (cons 0 0 (cons 4099726558 0 (cons 0 0 (cons 0 12469422411 nil)))) <|
  .cons 8 8 (cons 0 0 (cons 342495784649 0 (cons 0 0 (cons 0 82270274893 nil)))) <|
  .cons 8 10 (cons 0 103376053206 (cons 0 0 (cons 112671793637 0 (cons 0 0 (cons 52629364755 0 nil))))) <|
  .cons 8 11 (cons 0 0 (cons 0 384239934017 (cons 0 0 (cons 27508940859 0 nil)))) <|
  .cons 8 12 (cons 0 19158485872 (cons 0 0 (cons 95969592136 0 (cons 0 0 (cons 0 80039875227 nil))))) <|
  .cons 8 13 (cons 0 0 (cons 0 2677867384 (cons 0 0 (cons 3000122570 0 nil)))) <|
  .cons 8 14 (cons 0 17312519812 (cons 0 0 (cons 0 6644997535 (cons 0 0 (cons 29075340593 0 nil))))) <|
  .cons 8 15 (cons 0 0 (cons 17485538597 0 (cons 0 0 (cons 0 21792583428 nil)))) <|
  .cons 8 16 (cons 0 0 (cons 31920155359 0 (cons 0 0 (cons 0 42952367462 nil)))) <|
  .cons 8 17 (cons 20291499377 0 (cons 0 0 (cons 28372698598 0 (cons 0 0 (cons 0 50801945686 nil))))) <|
  .cons 9 9 (cons 0 0 (cons 342495784649 0 (cons 0 0 (cons 0 82270274893 nil)))) <|
  .cons 9 10 (cons 0 0 (cons 384239934017 0 (cons 0 0 (cons 0 27508940859 nil)))) <|
  .cons 9 11 (cons 0 103376053206 (cons 0 0 (cons 112671793637 0 (cons 0 0 (cons 52629364755 0 nil))))) <|
  .cons 9 12 (cons 0 0 (cons 2677867384 0 (cons 0 0 (cons 0 3000122570 nil)))) <|
  .cons 9 13 (cons 0 19158485872 (cons 0 0 (cons 95969592136 0 (cons 0 0 (cons 0 80039875227 nil))))) <|
  .cons 9 14 (cons 0 0 (cons 0 17485538597 (cons 0 0 (cons 21792583428 0 nil)))) <|
  .cons 9 15 (cons 0 17312519812 (cons 0 0 (cons 0 6644997535 (cons 0 0 (cons 29075340593 0 nil))))) <|
  .cons 9 16 (cons 0 20291499377 (cons 0 0 (cons 0 28372698598 (cons 0 0 (cons 50801945686 0 nil))))) <|
  .cons 9 17 (cons 0 0 (cons 31920155359 0 (cons 0 0 (cons 0 42952367462 nil)))) <|
  .cons 10 10 (cons 0 0 (cons 747392957016 0 (cons 0 0 (cons 0 130675629455 nil)))) <|
  .cons 10 12 (cons 0 0 (cons 13432536217 0 (cons 0 0 (cons 0 16792538326 nil)))) <|
  .cons 10 13 (cons 0 1957570287 (cons 0 0 (cons 0 24591912996 (cons 0 0 (cons 27965081280 0 nil))))) <|
  .cons 10 14 (cons 0 0 (cons 0 3087154785 (cons 0 0 (cons 5902579139 0 nil)))) <|
  .cons 10 15 (cons 0 5882104020 (cons 0 0 (cons 18011776331 0 (cons 0 0 (cons 0 13797373808 nil))))) <|
  .cons 10 16 (cons 0 22351513754 (cons 0 0 (cons 46304914386 0 (cons 0 0 (cons 0 32280231048 nil))))) <|
  .cons 10 17 (cons 0 0 (cons 0 51145356743 (cons 0 0 (cons 54336250166 0 nil)))) <|
  .cons 11 11 (cons 0 0 (cons 747392957016 0 (cons 0 0 (cons 0 130675629455 nil)))) <|
  .cons 11 12 (cons 1957570287 0 (cons 0 0 (cons 24591912996 0 (cons 0 0 (cons 0 27965081280 nil))))) <|
  .cons 11 13 (cons 0 0 (cons 13432536217 0 (cons 0 0 (cons 0 16792538326 nil)))) <|
  .cons 11 14 (cons 5882104020 0 (cons 0 0 (cons 0 18011776331 (cons 0 0 (cons 13797373808 0 nil))))) <|
  .cons 11 15 (cons 0 0 (cons 0 3087154785 (cons 0 0 (cons 5902579139 0 nil)))) <|
  .cons 11 16 (cons 0 0 (cons 51145356743 0 (cons 0 0 (cons 0 54336250166 nil)))) <|
  .cons 11 17 (cons 0 22351513754 (cons 0 0 (cons 46304914386 0 (cons 0 0 (cons 0 32280231048 nil))))) <|
  .cons 12 12 (cons 0 0 (cons 73681733102 0 (cons 0 0 (cons 0 26361932484 nil)))) <|
  .cons 12 14 (cons 0 0 (cons 0 73765681127 (cons 0 0 (cons 79716402963 0 nil)))) <|
  .cons 12 15 (cons 26947570128 0 (cons 0 0 (cons 52367746789 0 (cons 0 0 (cons 0 30363284354 nil))))) <|
  .cons 12 16 (cons 121840804951 0 (cons 0 0 (cons 263086817991 0 (cons 0 0 (cons 0 137153370410 nil))))) <|
  .cons 12 17 (cons 0 0 (cons 0 2840165868 (cons 0 0 (cons 2921710446 0 nil)))) <|
  .cons 13 13 (cons 0 0 (cons 73681733102 0 (cons 0 0 (cons 0 26361932484 nil)))) <|
  .cons 13 14 (cons 0 26947570128 (cons 0 0 (cons 0 52367746789 (cons 0 0 (cons 30363284354 0 nil))))) <|
  .cons 13 15 (cons 0 0 (cons 0 73765681127 (cons 0 0 (cons 79716402963 0 nil)))) <|
  .cons 13 16 (cons 0 0 (cons 2840165868 0 (cons 0 0 (cons 0 2921710446 nil)))) <|
  .cons 13 17 (cons 121840804951 0 (cons 0 0 (cons 263086817991 0 (cons 0 0 (cons 0 137153370410 nil))))) <|
  .cons 14 14 (cons 0 0 (cons 127020779438 0 (cons 0 0 (cons 41746986032 0 nil)))) <|
  .cons 14 16 (cons 136481760825 0 (cons 0 0 (cons 0 332560542775 (cons 0 0 (cons 218784962915 0 nil))))) <|
  .cons 14 17 (cons 0 0 (cons 0 215248909035 (cons 0 0 (cons 71028676656 0 nil)))) <|
  .cons 15 15 (cons 0 0 (cons 127020779438 0 (cons 0 0 (cons 41746986032 0 nil)))) <|
  .cons 15 16 (cons 0 0 (cons 215248909035 0 (cons 0 0 (cons 0 71028676656 nil)))) <|
  .cons 15 17 (cons 136481760825 0 (cons 0 0 (cons 0 332560542775 (cons 0 0 (cons 218784962915 0 nil))))) <|
  .cons 16 16 (cons 0 0 (cons 649900136738 0 (cons 0 0 (cons 0 129634229877 nil)))) <|
  .cons 17 17 (cons 0 0 (cons 649900136738 0 (cons 0 0 (cons 0 129634229877 nil)))) <|
  .nil

theorem checkB10 : check18 64 15 506250000000 1 2 0 5 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
    [true, false, true, false, false, true, false, true, false, true, true, false, true, false, true, false, false, true]
    ⟨(cons 3117237500 0 (cons 0 0 (cons 0 12468950000 (cons 0 0 (cons 18703425000 0 (cons 0 0 (cons 0 12468950000 (cons 0 0 (cons 3117237500 0 nil))))))))), (cons 56180137500 0 (cons 0 0 (cons 0 112360275000 (cons 0 0 (cons 56180137500 0 nil))))), (cons 28055137500 0 (cons 0 0 (cons 0 56110275000 (cons 0 0 (cons 28055137500 0 nil))))), nil, (cons 465750000000 0 (cons 0 0 (cons 0 1397250000000 (cons 0 0 (cons 1397250000000 0 (cons 0 0 (cons 0 465750000000 nil)))))))⟩
    ⟨(cons 45296975000 0 (cons 0 0 (cons 0 181187900000 (cons 0 0 (cons 271781850000 0 (cons 0 0 (cons 0 181187900000 (cons 0 0 (cons 45296975000 0 nil))))))))), (cons 463922775000 0 (cons 0 0 (cons 0 927845550000 (cons 0 0 (cons 463922775000 0 nil))))), (cons 759235275000 0 (cons 0 0 (cons 0 1518470550000 (cons 0 0 (cons 759235275000 0 nil))))), (cons 281250000000 0 (cons 0 0 (cons 0 562500000000 (cons 0 0 (cons 281250000000 0 nil))))), (cons 931500000000 0 (cons 0 0 (cons 0 2794500000000 (cons 0 0 (cons 2794500000000 0 (cons 0 0 (cons 0 931500000000 nil)))))))⟩
    ⟨(cons 157248103640 0 (cons 0 0 (cons 0 652546168310 (cons 0 0 (cons 1063895411010 0 (cons 0 0 (cons 0 881815927970 (cons 0 0 (cons 435549340580 0 (cons 0 0 (cons 0 168724215810 (cons 0 0 (cons 53127351090 0 (cons 0 0 (cons 0 6733894230 nil))))))))))))))), (cons 1518610275000 0 (cons 0 0 (cons 0 3037220550000 (cons 0 0 (cons 1518610275000 0 nil))))), (cons 2821482932760 0 (cons 0 0 (cons 0 5854949649270 (cons 0 0 (cons 3481176467790 0 (cons 0 0 (cons 0 744040766880 (cons 0 0 (cons 356936063670 0 (cons 0 0 (cons 0 60605048070 nil))))))))))), (cons 562500000000 0 (cons 0 0 (cons 0 1125000000000 (cons 0 0 (cons 562500000000 0 nil))))), (cons 931500000000 0 (cons 0 0 (cons 0 2794500000000 (cons 0 0 (cons 2794500000000 0 (cons 0 0 (cons 0 931500000000 nil)))))))⟩
    (cons 0 0 (cons 0 44568660780 (cons 0 0 (cons 238691261160 0 (cons 0 0 (cons 0 527227223940 (cons 0 0 (cons 615670329600 0 (cons 0 0 (cons 0 404331174900 (cons 0 0 (cons 146816745480 0 (cons 0 0 (cons 0 27352106460 (cons 0 0 (cons 2300829840 0 nil)))))))))))))))) (cons 0 0 (cons 0 401117947020 (cons 0 0 (cons 1345985456400 0 (cons 0 0 (cons 0 1651956155640 (cons 0 0 (cons 891135198720 0 (cons 0 0 (cons 0 204754021020 (cons 0 0 (cons 20707468560 0 nil)))))))))))) (cons 0 15318369702 (cons 0 0 (cons 153369151839 0 (cons 0 0 (cons 0 412106392980 (cons 0 0 (cons 476221198293 0 (cons 0 0 (cons 0 259222200534 (cons 0 0 (cons 62551827801 0 (cons 0 0 (cons 0 4776205392 (cons 0 0 (cons 0 719009325 nil)))))))))))))))
    certB10 = true := by decide +kernel

theorem triple : ∀ u₀ v₀ o₀ u₁ v₁ o₁ u₂ v₂ o₂, IsMode (2 / 3) 0 u₀ v₀ o₀ → IsMode (2 / 3) (5 / 3) u₁ v₁ o₁ → IsMode (2 / 3) (2 * (5 / 3)) u₂ v₂ o₂ →
    0 ≤ ∫ y in (-1 : ℝ)..1, (dens (25 / 552) (1 / 20000) (fun _ => 1) (fun _ => 0) (2 / 3) 0 u₀ v₀ o₀ y / 2 + dens (25 / 552) (1 / 20000) (fun _ => 1) (fun _ => 0) (2 / 3) (5 / 3) u₁ v₁ o₁ y +
      dens (25 / 552) (1 / 20000) (fun _ => 1) (fun y => 1597 / 50000 * Roll.σ y) (2 / 3) (2 * (5 / 3)) u₂ v₂ o₂ y - link (fun y => 1597 / 50000 * Roll.R₁ y) (fun y => 1597 / 50000 * Roll.B y) v₀ o₀ v₁ o₁ y -
      link (fun y => 1597 / 50000 * Roll.R₁ y) (fun y => 1597 / 50000 * Roll.B y) v₁ o₁ v₂ o₂ y) := by
  intro u₀ v₀ o₀ u₁ v₁ o₁ u₂ v₂ o₂ h₀ h₁ h₂
  exact three_modes_nonneg h₀ h₁ h₂ (d := 3) (by norm_num) checkB10 (N := 2794500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring⟩
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring⟩
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring⟩
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring⟩

end ShearStability.Cert.BoxC
