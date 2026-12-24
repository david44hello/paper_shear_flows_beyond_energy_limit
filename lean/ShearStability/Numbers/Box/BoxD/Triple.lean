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

namespace ShearStability.Cert.BoxD

open Row

noncomputable def certB10 : Form :=
  .cons 0 0 (cons 0 0 (cons 40024583560437 0 (cons 0 0 (cons 376718175446 0 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 2817047839305 (cons 0 0 (cons 2963456473445 0 nil)))) <|
  .cons 0 3 (cons 25364537690626 0 (cons 0 0 (cons 64808942609181 0 (cons 0 0 (cons 0 28358293170268 nil))))) <|
  .cons 0 4 (cons 18832276605 0 (cons 0 0 (cons 0 104682933484 (cons 0 0 (cons 107184695519 0 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 33021672076 (cons 0 0 (cons 44810437518 0 nil)))) <|
  .cons 0 6 (cons 72283129482 0 (cons 0 0 (cons 0 22946812676 (cons 0 0 (cons 0 28840753469 nil))))) <|
  .cons 0 7 (cons 0 0 (cons 97208097448 0 (cons 0 0 (cons 0 166372552724 nil)))) <|
  .cons 0 8 (cons 90767155141 0 (cons 0 0 (cons 294342703593 0 (cons 0 0 (cons 0 342362345837 nil))))) <|
  .cons 0 9 (cons 0 0 (cons 450689172152 0 (cons 0 0 (cons 0 507036907915 nil)))) <|
  .cons 0 10 (cons 0 0 (cons 145337167159 0 (cons 0 0 (cons 0 75579544921 nil)))) <|
  .cons 0 11 (cons 25728924913 0 (cons 0 0 (cons 0 18363192593 (cons 0 0 (cons 0 144238485858 nil))))) <|
  .cons 0 12 (cons 0 0 (cons 0 16149386824 (cons 0 0 (cons 16391170928 0 nil)))) <|
  .cons 0 13 (cons 0 2625819373 (cons 0 0 (cons 0 12909849338 (cons 0 0 (cons 18162974410 0 nil))))) <|
  .cons 0 14 (cons 0 0 (cons 6915040367 0 (cons 0 0 (cons 0 6251976034 nil)))) <|
  .cons 0 15 (cons 0 5633420153 (cons 0 0 (cons 32356764286 0 (cons 0 0 (cons 0 27826710823 nil))))) <|
  .cons 0 16 (cons 0 17967997146 (cons 0 0 (cons 0 43531118351 (cons 0 0 (cons 67708462564 0 nil))))) <|
  .cons 0 17 (cons 0 0 (cons 0 53574060830 (cons 0 0 (cons 67581135851 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 40024583560437 0 (cons 0 0 (cons 376718175446 0 nil)))) <|
  .cons 1 2 (cons 0 25364537690626 (cons 0 0 (cons 0 64808942609181 (cons 0 0 (cons 28358293170268 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 2817047839305 (cons 0 0 (cons 2963456473445 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 33021672076 0 (cons 0 0 (cons 0 44810437518 nil)))) <|
  .cons 1 5 (cons 18832276605 0 (cons 0 0 (cons 0 104682933484 (cons 0 0 (cons 107184695519 0 nil))))) <|
  .cons 1 6 (cons 0 0 (cons 0 97208097448 (cons 0 0 (cons 166372552724 0 nil)))) <|
  .cons 1 7 (cons 72283129482 0 (cons 0 0 (cons 0 22946812676 (cons 0 0 (cons 0 28840753469 nil))))) <|
  .cons 1 8 (cons 0 0 (cons 0 450689172152 (cons 0 0 (cons 507036907915 0 nil)))) <|
  .cons 1 9 (cons 90767155141 0 (cons 0 0 (cons 294342703593 0 (cons 0 0 (cons 0 342362345837 nil))))) <|
  .cons 1 10 (cons 0 25728924913 (cons 0 0 (cons 18363192593 0 (cons 0 0 (cons 144238485858 0 nil))))) <|
  .cons 1 11 (cons 0 0 (cons 145337167159 0 (cons 0 0 (cons 0 75579544921 nil)))) <|
  .cons 1 12 (cons 2625819373 0 (cons 0 0 (cons 12909849338 0 (cons 0 0 (cons 0 18162974410 nil))))) <|
  .cons 1 13 (cons 0 0 (cons 0 16149386824 (cons 0 0 (cons 16391170928 0 nil)))) <|
  .cons 1 14 (cons 5633420153 0 (cons 0 0 (cons 0 32356764286 (cons 0 0 (cons 27826710823 0 nil))))) <|
  .cons 1 15 (cons 0 0 (cons 6915040367 0 (cons 0 0 (cons 0 6251976034 nil)))) <|
  .cons 1 16 (cons 0 0 (cons 53574060830 0 (cons 0 0 (cons 0 67581135851 nil)))) <|
  .cons 1 17 (cons 0 17967997146 (cons 0 0 (cons 0 43531118351 (cons 0 0 (cons 67708462564 0 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 53306064121963 0 (cons 0 0 (cons 0 16308129854687 nil)))) <|
  .cons 2 4 (cons 68813022491 0 (cons 0 0 (cons 0 316875145897 (cons 0 0 (cons 284377824455 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 85093905216 0 (cons 0 0 (cons 0 105831975720 nil)))) <|
  .cons 2 6 (cons 4865555979 0 (cons 0 0 (cons 0 158467266306 (cons 0 0 (cons 110582893728 0 nil))))) <|
  .cons 2 7 (cons 0 0 (cons 0 2378431539 (cons 0 0 (cons 0 42708405084 nil)))) <|
  .cons 2 8 (cons 0 11056806797 (cons 0 0 (cons 0 43992637229 (cons 0 0 (cons 83715669672 0 nil))))) <|
  .cons 2 9 (cons 0 0 (cons 0 339598531899 (cons 0 0 (cons 329096921435 0 nil)))) <|
  .cons 2 10 (cons 0 0 (cons 0 279499698512 (cons 0 0 (cons 165247002705 0 nil)))) <|
  .cons 2 11 (cons 163653234770 0 (cons 0 0 (cons 0 450698160207 (cons 0 0 (cons 185410788352 0 nil))))) <|
  .cons 2 12 (cons 0 0 (cons 0 14827481827 (cons 0 0 (cons 18571186423 0 nil)))) <|
  .cons 2 13 (cons 7640421081 0 (cons 0 0 (cons 0 6820374575 (cons 0 0 (cons 0 1771856685 nil))))) <|
  .cons 2 14 (cons 0 0 (cons 0 12108931121 (cons 0 0 (cons 13085975408 0 nil)))) <|
  .cons 2 15 (cons 4315536736 0 (cons 0 0 (cons 0 8877976906 (cons 0 0 (cons 3951824739 0 nil))))) <|
  .cons 2 16 (cons 32185759100 0 (cons 0 0 (cons 0 225600200074 (cons 0 0 (cons 219581004692 0 nil))))) <|
  .cons 2 17 (cons 0 0 (cons 87955130754 0 (cons 0 0 (cons 0 95456501727 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 53306064121963 0 (cons 0 0 (cons 0 16308129854687 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 0 85093905216 (cons 0 0 (cons 105831975720 0 nil)))) <|
  .cons 3 5 (cons 68813022491 0 (cons 0 0 (cons 0 316875145897 (cons 0 0 (cons 284377824455 0 nil))))) <|
  .cons 3 6 (cons 0 0 (cons 2378431539 0 (cons 0 0 (cons 42708405084 0 nil)))) <|
  .cons 3 7 (cons 4865555979 0 (cons 0 0 (cons 0 158467266306 (cons 0 0 (cons 110582893728 0 nil))))) <|
  .cons 3 8 (cons 0 0 (cons 339598531899 0 (cons 0 0 (cons 0 329096921435 nil)))) <|
  .cons 3 9 (cons 0 11056806797 (cons 0 0 (cons 0 43992637229 (cons 0 0 (cons 83715669672 0 nil))))) <|
  .cons 3 10 (cons 0 163653234770 (cons 0 0 (cons 450698160207 0 (cons 0 0 (cons 0 185410788352 nil))))) <|
  .cons 3 11 (cons 0 0 (cons 0 279499698512 (cons 0 0 (cons 165247002705 0 nil)))) <|
  .cons 3 12 (cons 0 7640421081 (cons 0 0 (cons 6820374575 0 (cons 0 0 (cons 1771856685 0 nil))))) <|
  .cons 3 13 (cons 0 0 (cons 0 14827481827 (cons 0 0 (cons 18571186423 0 nil)))) <|
  .cons 3 14 (cons 0 4315536736 (cons 0 0 (cons 8877976906 0 (cons 0 0 (cons 0 3951824739 nil))))) <|
  .cons 3 15 (cons 0 0 (cons 0 12108931121 (cons 0 0 (cons 13085975408 0 nil)))) <|
  .cons 3 16 (cons 0 0 (cons 0 87955130754 (cons 0 0 (cons 95456501727 0 nil)))) <|
  .cons 3 17 (cons 32185759100 0 (cons 0 0 (cons 0 225600200074 (cons 0 0 (cons 219581004692 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 17344992264432 0 (cons 0 0 (cons 0 6978788645647 nil)))) <|
  .cons 4 6 (cons 0 0 (cons 0 1805570963929 (cons 0 0 (cons 1535917252852 0 nil)))) <|
  .cons 4 7 (cons 0 234013796292 (cons 0 0 (cons 1426625562288 0 (cons 0 0 (cons 0 1306791487384 nil))))) <|
  .cons 4 8 (cons 0 0 (cons 0 10639906189062 (cons 0 0 (cons 12037464854711 0 nil)))) <|
  .cons 4 9 (cons 0 94759843116 (cons 0 0 (cons 0 1006041348355 (cons 0 0 (cons 1157959586933 0 nil))))) <|
  .cons 4 10 (cons 1104741135374 0 (cons 0 0 (cons 0 1945856966963 (cons 0 0 (cons 0 150492304864 nil))))) <|
  .cons 4 11 (cons 0 0 (cons 587957242252 0 (cons 0 0 (cons 0 786035706235 nil)))) <|
  .cons 4 12 (cons 317881729407 0 (cons 0 0 (cons 0 1146764873399 (cons 0 0 (cons 941738903460 0 nil))))) <|
  .cons 4 13 (cons 0 0 (cons 0 104882611168 (cons 0 0 (cons 141541214454 0 nil)))) <|
  .cons 4 14 (cons 380304209393 0 (cons 0 0 (cons 0 1169793820697 (cons 0 0 (cons 695228761355 0 nil))))) <|
  .cons 4 15 (cons 0 0 (cons 0 578424122301 (cons 0 0 (cons 661135986310 0 nil)))) <|
  .cons 4 16 (cons 0 0 (cons 0 762394844573 (cons 0 0 (cons 1117331272314 0 nil)))) <|
  .cons 4 17 (cons 0 454653227812 (cons 0 0 (cons 1276256601143 0 (cons 0 0 (cons 0 692972845303 nil))))) <|
  .cons 5 5 (cons 0 0 (cons 17344992264432 0 (cons 0 0 (cons 0 6978788645647 nil)))) <|
  .cons 5 6 (cons 234013796292 0 (cons 0 0 (cons 0 1426625562288 (cons 0 0 (cons 1306791487384 0 nil))))) <|
  .cons 5 7 (cons 0 0 (cons 0 1805570963929 (cons 0 0 (cons 1535917252852 0 nil)))) <|
  .cons 5 8 (cons 94759843116 0 (cons 0 0 (cons 1006041348355 0 (cons 0 0 (cons 0 1157959586933 nil))))) <|
  .cons 5 9 (cons 0 0 (cons 0 10639906189062 (cons 0 0 (cons 12037464854711 0 nil)))) <|
  .cons 5 10 (cons 0 0 (cons 0 587957242252 (cons 0 0 (cons 786035706235 0 nil)))) <|
  .cons 5 11 (cons 1104741135374 0 (cons 0 0 (cons 0 1945856966963 (cons 0 0 (cons 0 150492304864 nil))))) <|
  .cons 5 12 (cons 0 0 (cons 104882611168 0 (cons 0 0 (cons 0 141541214454 nil)))) <|
  .cons 5 13 (cons 317881729407 0 (cons 0 0 (cons 0 1146764873399 (cons 0 0 (cons 941738903460 0 nil))))) <|
  .cons 5 14 (cons 0 0 (cons 578424122301 0 (cons 0 0 (cons 0 661135986310 nil)))) <|
  .cons 5 15 (cons 380304209393 0 (cons 0 0 (cons 0 1169793820697 (cons 0 0 (cons 695228761355 0 nil))))) <|
  .cons 5 16 (cons 454653227812 0 (cons 0 0 (cons 0 1276256601143 (cons 0 0 (cons 692972845303 0 nil))))) <|
  .cons 5 17 (cons 0 0 (cons 0 762394844573 (cons 0 0 (cons 1117331272314 0 nil)))) <|
  .cons 6 6 (cons 0 0 (cons 6508806455660 0 (cons 0 0 (cons 1847350433006 0 nil)))) <|
  .cons 6 8 (cons 0 0 (cons 0 12910873001311 (cons 0 0 (cons 14145623948483 0 nil)))) <|
  .cons 6 9 (cons 3386604494073 0 (cons 0 0 (cons 12478116900044 0 (cons 0 0 (cons 0 2443060602854 nil))))) <|
  .cons 6 10 (cons 7704921500979 0 (cons 0 0 (cons 46310794672010 0 (cons 0 0 (cons 0 13087640473963 nil))))) <|
  .cons 6 11 (cons 0 0 (cons 0 2259126211702 (cons 0 0 (cons 1949296580439 0 nil)))) <|
  .cons 6 12 (cons 0 181275067345 (cons 0 0 (cons 924631814908 0 (cons 0 0 (cons 0 813048996508 nil))))) <|
  .cons 6 13 (cons 0 0 (cons 0 63376958056 (cons 0 0 (cons 53897573282 0 nil)))) <|
  .cons 6 14 (cons 0 317750707206 (cons 0 0 (cons 0 267080448010 (cons 0 0 (cons 732295863138 0 nil))))) <|
  .cons 6 15 (cons 0 0 (cons 0 142849925739 (cons 0 0 (cons 152445981559 0 nil)))) <|
  .cons 6 16 (cons 0 0 (cons 0 320895754217 (cons 0 0 (cons 50248109270 0 nil)))) <|
  .cons 6 17 (cons 237661046718 0 (cons 0 0 (cons 0 719602227294 (cons 0 0 (cons 395893463699 0 nil))))) <|
  .cons 7 7 (cons 0 0 (cons 6508806455660 0 (cons 0 0 (cons 1847350433006 0 nil)))) <|
  .cons 7 8 (cons 0 3386604494073 (cons 0 0 (cons 0 12478116900044 (cons 0 0 (cons 2443060602854 0 nil))))) <|
  .cons 7 9 (cons 0 0 (cons 0 12910873001311 (cons 0 0 (cons 14145623948483 0 nil)))) <|
  .cons 7 10 (cons 0 0 (cons 2259126211702 0 (cons 0 0 (cons 0 1949296580439 nil)))) <|
  .cons 7 11 (cons 7704921500979 0 (cons 0 0 (cons 46310794672010 0 (cons 0 0 (cons 0 13087640473963 nil))))) <|
  .cons 7 12 (cons 0 0 (cons 63376958056 0 (cons 0 0 (cons 0 53897573282 nil)))) <|
  .cons 7 13 (cons 0 181275067345 (cons 0 0 (cons 924631814908 0 (cons 0 0 (cons 0 813048996508 nil))))) <|
  .cons 7 14 (cons 0 0 (cons 142849925739 0 (cons 0 0 (cons 0 152445981559 nil)))) <|
  .cons 7 15 (cons 0 317750707206 (cons 0 0 (cons 0 267080448010 (cons 0 0 (cons 732295863138 0 nil))))) <|
  .cons 7 16 (cons 0 237661046718 (cons 0 0 (cons 719602227294 0 (cons 0 0 (cons 0 395893463699 nil))))) <|
  .cons 7 17 (cons 0 0 (cons 0 320895754217 (cons 0 0 (cons 50248109270 0 nil)))) <|
  .cons 8 8 (cons 0 0 (cons 39531708579589 0 (cons 0 0 (cons 0 8668598639859 nil)))) <|
  .cons 8 10 (cons 0 13379292586928 (cons 0 0 (cons 13694635052989 0 (cons 0 0 (cons 8876376552246 0 nil))))) <|
  .cons 8 11 (cons 0 0 (cons 0 39123459422780 (cons 0 0 (cons 3913996463290 0 nil)))) <|
  .cons 8 12 (cons 0 668132107091 (cons 0 0 (cons 3132408273266 0 (cons 0 0 (cons 0 2523515504325 nil))))) <|
  .cons 8 13 (cons 0 0 (cons 3684416883 0 (cons 0 0 (cons 12165031721 0 nil)))) <|
  .cons 8 14 (cons 0 1213089143339 (cons 0 0 (cons 0 151242376253 (cons 0 0 (cons 1681824225314 0 nil))))) <|
  .cons 8 15 (cons 0 0 (cons 668581557871 0 (cons 0 0 (cons 0 728689106564 nil)))) <|
  .cons 8 16 (cons 0 0 (cons 0 282699567724 (cons 0 0 (cons 247604065473 0 nil)))) <|
  .cons 8 17 (cons 981085577221 0 (cons 0 0 (cons 905900041032 0 (cons 0 0 (cons 0 1872872300599 nil))))) <|
  .cons 9 9 (cons 0 0 (cons 39531708579589 0 (cons 0 0 (cons 0 8668598639859 nil)))) <|
  .cons 9 10 (cons 0 0 (cons 39123459422780 0 (cons 0 0 (cons 0 3913996463290 nil)))) <|
  .cons 9 11 (cons 0 13379292586928 (cons 0 0 (cons 13694635052989 0 (cons 0 0 (cons 8876376552246 0 nil))))) <|
  .cons 9 12 (cons 0 0 (cons 0 3684416883 (cons 0 0 (cons 0 12165031721 nil)))) <|
  .cons 9 13 (cons 0 668132107091 (cons 0 0 (cons 3132408273266 0 (cons 0 0 (cons 0 2523515504325 nil))))) <|
  .cons 9 14 (cons 0 0 (cons 0 668581557871 (cons 0 0 (cons 728689106564 0 nil)))) <|
  .cons 9 15 (cons 0 1213089143339 (cons 0 0 (cons 0 151242376253 (cons 0 0 (cons 1681824225314 0 nil))))) <|
  .cons 9 16 (cons 0 981085577221 (cons 0 0 (cons 0 905900041032 (cons 0 0 (cons 1872872300599 0 nil))))) <|
  .cons 9 17 (cons 0 0 (cons 0 282699567724 (cons 0 0 (cons 247604065473 0 nil)))) <|
  .cons 10 10 (cons 0 0 (cons 96310511859869 0 (cons 0 0 (cons 0 15613566329379 nil)))) <|
  .cons 10 12 (cons 0 0 (cons 453670643025 0 (cons 0 0 (cons 0 597774695061 nil)))) <|
  .cons 10 13 (cons 0 15511110765 (cons 0 0 (cons 0 652110233145 (cons 0 0 (cons 668486496805 0 nil))))) <|
  .cons 10 14 (cons 0 0 (cons 0 929032892404 (cons 0 0 (cons 1135679665052 0 nil)))) <|
  .cons 10 15 (cons 0 423635049635 (cons 0 0 (cons 845045983003 0 (cons 0 0 (cons 0 487239523162 nil))))) <|
  .cons 10 16 (cons 0 686427849226 (cons 0 0 (cons 201681996635 0 (cons 0 0 (cons 0 257790025753 nil))))) <|
  .cons 10 17 (cons 0 0 (cons 0 1853975439995 (cons 0 0 (cons 1730155540125 0 nil)))) <|
  .cons 11 11 (cons 0 0 (cons 96310511859869 0 (cons 0 0 (cons 0 15613566329379 nil)))) <|
  .cons 11 12 (cons 15511110765 0 (cons 0 0 (cons 652110233145 0 (cons 0 0 (cons 0 668486496805 nil))))) <|
  .cons 11 13 (cons 0 0 (cons 453670643025 0 (cons 0 0 (cons 0 597774695061 nil)))) <|
  .cons 11 14 (cons 423635049635 0 (cons 0 0 (cons 0 845045983003 (cons 0 0 (cons 487239523162 0 nil))))) <|
  .cons 11 15 (cons 0 0 (cons 0 929032892404 (cons 0 0 (cons 1135679665052 0 nil)))) <|
  .cons 11 16 (cons 0 0 (cons 1853975439995 0 (cons 0 0 (cons 0 1730155540125 nil)))) <|
  .cons 11 17 (cons 0 686427849226 (cons 0 0 (cons 201681996635 0 (cons 0 0 (cons 0 257790025753 nil))))) <|
  .cons 12 12 (cons 0 0 (cons 2496777185022 0 (cons 0 0 (cons 0 962216934013 nil)))) <|
  .cons 12 14 (cons 0 0 (cons 0 4686272956815 (cons 0 0 (cons 5063164644270 0 nil)))) <|
  .cons 12 15 (cons 1417258841086 0 (cons 0 0 (cons 2323797324015 0 (cons 0 0 (cons 0 1346230788927 nil))))) <|
  .cons 12 16 (cons 8154713469985 0 (cons 0 0 (cons 17611967560006 0 (cons 0 0 (cons 0 9734666869754 nil))))) <|
  .cons 12 17 (cons 0 0 (cons 0 275877612765 (cons 0 0 (cons 302658921601 0 nil)))) <|
  .cons 13 13 (cons 0 0 (cons 2496777185022 0 (cons 0 0 (cons 0 962216934013 nil)))) <|
  .cons 13 14 (cons 0 1417258841086 (cons 0 0 (cons 0 2323797324015 (cons 0 0 (cons 1346230788927 0 nil))))) <|
  .cons 13 15 (cons 0 0 (cons 0 4686272956815 (cons 0 0 (cons 5063164644270 0 nil)))) <|
  .cons 13 16 (cons 0 0 (cons 275877612765 0 (cons 0 0 (cons 0 302658921601 nil)))) <|
  .cons 13 17 (cons 8154713469985 0 (cons 0 0 (cons 17611967560006 0 (cons 0 0 (cons 0 9734666869754 nil))))) <|
  .cons 14 14 (cons 0 0 (cons 15169020987825 0 (cons 0 0 (cons 5719442288249 0 nil)))) <|
  .cons 14 16 (cons 16883383988486 0 (cons 0 0 (cons 0 40948711039930 (cons 0 0 (cons 26898194140382 0 nil))))) <|
  .cons 14 17 (cons 0 0 (cons 0 21311380436546 (cons 0 0 (cons 7224684051411 0 nil)))) <|
  .cons 15 15 (cons 0 0 (cons 15169020987825 0 (cons 0 0 (cons 5719442288249 0 nil)))) <|
  .cons 15 16 (cons 0 0 (cons 21311380436546 0 (cons 0 0 (cons 0 7224684051411 nil)))) <|
  .cons 15 17 (cons 16883383988486 0 (cons 0 0 (cons 0 40948711039930 (cons 0 0 (cons 26898194140382 0 nil))))) <|
  .cons 16 16 (cons 0 0 (cons 85762037434375 0 (cons 0 0 (cons 0 18637301366791 nil)))) <|
  .cons 17 17 (cons 0 0 (cons 85762037434375 0 (cons 0 0 (cons 0 18637301366791 nil)))) <|
  .nil

theorem checkB10 : check18 64 15 64800000000000 1 3 0 10 20 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2]
    [true, false, true, false, false, true, false, true, false, true, true, false, true, false, true, false, false, true]
    ⟨(cons 56008012500 0 (cons 0 0 (cons 0 224032050000 (cons 0 0 (cons 336048075000 0 (cons 0 0 (cons 0 224032050000 (cons 0 0 (cons 56008012500 0 nil))))))))), (cons 4041288450000 0 (cons 0 0 (cons 0 8082576900000 (cons 0 0 (cons 4041288450000 0 nil))))), (cons 2016288450000 0 (cons 0 0 (cons 0 4032576900000 (cons 0 0 (cons 2016288450000 0 nil))))), nil, (cons 29038500000000 0 (cons 0 0 (cons 0 87115500000000 (cons 0 0 (cons 87115500000000 0 (cons 0 0 (cons 0 29038500000000 nil)))))))⟩
    ⟨(cons 1362016025000 0 (cons 0 0 (cons 0 5448064100000 (cons 0 0 (cons 8172096150000 0 (cons 0 0 (cons 0 5448064100000 (cons 0 0 (cons 1362016025000 0 nil))))))))), (cons 53082576900000 0 (cons 0 0 (cons 0 106165153800000 (cons 0 0 (cons 53082576900000 0 nil))))), (cons 94032576900000 0 (cons 0 0 (cons 0 188065153800000 (cons 0 0 (cons 94032576900000 0 nil))))), (cons 27000000000000 0 (cons 0 0 (cons 0 54000000000000 (cons 0 0 (cons 27000000000000 0 nil))))), (cons 58077000000000 0 (cons 0 0 (cons 0 174231000000000 (cons 0 0 (cons 174231000000000 0 (cons 0 0 (cons 0 58077000000000 nil)))))))⟩
    ⟨(cons 5040925130840 0 (cons 0 0 (cons 0 20483474905235 (cons 0 0 (cons 31880237425185 0 (cons 0 0 (cons 0 23596125077945 (cons 0 0 (cons 8819244585230 0 (cons 0 0 (cons 0 2290661708985 (cons 0 0 (cons 721276363665 0 (cons 0 0 (cons 0 91421812755 nil))))))))))))))), (cons 188082576900000 0 (cons 0 0 (cons 0 376165153800000 (cons 0 0 (cons 188082576900000 0 nil))))), (cons 361473304710240 0 (cons 0 0 (cons 0 734458487167980 (cons 0 0 (cons 397298268260460 0 (cons 0 0 (cons 0 40405479117120 (cons 0 0 (cons 19383578573580 0 (cons 0 0 (cons 0 3291185259180 nil))))))))))), (cons 54000000000000 0 (cons 0 0 (cons 0 108000000000000 (cons 0 0 (cons 54000000000000 0 nil))))), (cons 58077000000000 0 (cons 0 0 (cons 0 174231000000000 (cons 0 0 (cons 174231000000000 0 (cons 0 0 (cons 0 58077000000000 nil)))))))⟩
    (cons 0 0 (cons 0 605080451430 (cons 0 0 (cons 3240559925460 0 (cons 0 0 (cons 0 7157829763890 (cons 0 0 (cons 8358565737600 0 (cons 0 0 (cons 0 5489348020650 (cons 0 0 (cons 1993237873380 0 (cons 0 0 (cons 0 371342208510 (cons 0 0 (cons 31236908040 0 nil)))))))))))))))) (cons 0 0 (cons 0 21782896251480 (cons 0 0 (cons 73094364813600 0 (cons 0 0 (cons 0 89710245621360 (cons 0 0 (cons 48393510497280 0 (cons 0 0 (cons 0 11119262127480 (cons 0 0 (cons 1124528689440 0 nil)))))))))))) (cons 0 415935587574 (cons 0 0 (cons 4164391480743 0 (cons 0 0 (cons 0 11189814454260 (cons 0 0 (cons 12930706581741 0 (cons 0 0 (cons 0 7038590945958 (cons 0 0 (cons 1698453017937 0 (cons 0 0 (cons 0 129687025104 (cons 0 0 (cons 0 19523067525 nil)))))))))))))))
    certB10 = true := by decide +kernel

theorem triple : ∀ u₀ v₀ o₀ u₁ v₁ o₁ u₂ v₂ o₂, IsMode (1 / 2) 0 u₀ v₀ o₀ → IsMode (1 / 2) (5 / 3) u₁ v₁ o₁ → IsMode (1 / 2) (2 * (5 / 3)) u₂ v₂ o₂ →
    0 ≤ ∫ y in (-1 : ℝ)..1, (dens (100 / 2151) (1 / 20000) (fun _ => 1) (fun _ => 0) (1 / 2) 0 u₀ v₀ o₀ y / 2 + dens (100 / 2151) (1 / 20000) (fun _ => 1) (fun _ => 0) (1 / 2) (5 / 3) u₁ v₁ o₁ y +
      dens (100 / 2151) (1 / 20000) (fun _ => 1) (fun y => 1391 / 100000 * Roll.σ y) (1 / 2) (2 * (5 / 3)) u₂ v₂ o₂ y - link (fun y => 1391 / 100000 * Roll.R₁ y) (fun y => 1391 / 100000 * Roll.B y) v₀ o₀ v₁ o₁ y -
      link (fun y => 1391 / 100000 * Roll.R₁ y) (fun y => 1391 / 100000 * Roll.B y) v₁ o₁ v₂ o₂ y) := by
  intro u₀ v₀ o₀ u₁ v₁ o₁ u₂ v₂ o₂ h₀ h₁ h₂
  exact three_modes_nonneg h₀ h₁ h₂ (d := 6) (by norm_num) checkB10 (N := 348462000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring⟩
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring⟩
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring⟩
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring⟩

end ShearStability.Cert.BoxD
