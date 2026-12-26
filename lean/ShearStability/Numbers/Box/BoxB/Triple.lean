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

namespace ShearStability.Cert.BoxB

open Row

noncomputable def certB10 : Form :=
  .cons 0 0 (cons 0 0 (cons 208179733769 0 (cons 0 0 (cons 0 26766120331 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 30474883896 (cons 0 0 (cons 31805735748 0 nil)))) <|
  .cons 0 3 (cons 123719467750 0 (cons 0 0 (cons 324069154228 0 (cons 0 0 (cons 0 172352901701 nil))))) <|
  .cons 0 4 (cons 3361524718 0 (cons 0 0 (cons 20687234478 0 (cons 0 0 (cons 0 26210188070 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 5977908057 (cons 0 0 (cons 7352782256 0 nil)))) <|
  .cons 0 6 (cons 28251636624 0 (cons 0 0 (cons 8343145948 0 (cons 0 0 (cons 0 25244907363 nil))))) <|
  .cons 0 7 (cons 0 0 (cons 32792745686 0 (cons 0 0 (cons 0 24118795169 nil)))) <|
  .cons 0 8 (cons 31243199121 0 (cons 0 0 (cons 4382339828 0 (cons 0 0 (cons 0 46321960241 nil))))) <|
  .cons 0 9 (cons 0 0 (cons 64446514518 0 (cons 0 0 (cons 0 55721006117 nil)))) <|
  .cons 0 10 (cons 0 0 (cons 40830143730 0 (cons 0 0 (cons 0 24356572840 nil)))) <|
  .cons 0 11 (cons 37566560399 0 (cons 0 0 (cons 2120465472 0 (cons 0 0 (cons 0 30174636795 nil))))) <|
  .cons 0 12 (cons 0 0 (cons 0 1651769627 (cons 0 0 (cons 0 26209568846 nil)))) <|
  .cons 0 13 (cons 2464295872 0 (cons 0 0 (cons 0 8658640777 (cons 0 0 (cons 0 563540679 nil))))) <|
  .cons 0 14 (cons 0 0 (cons 17041399552 0 (cons 0 0 (cons 0 15339111339 nil)))) <|
  .cons 0 15 (cons 1028553805 0 (cons 0 0 (cons 7995271169 0 (cons 0 0 (cons 0 32264202626 nil))))) <|
  .cons 0 16 (cons 0 2574460767 (cons 0 0 (cons 0 3159257803 (cons 0 0 (cons 0 68143804272 nil))))) <|
  .cons 0 17 (cons 0 0 (cons 0 12674825412 (cons 0 0 (cons 0 3801378247 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 208179733769 0 (cons 0 0 (cons 0 26766120331 nil)))) <|
  .cons 1 2 (cons 0 123719467750 (cons 0 0 (cons 0 324069154228 (cons 0 0 (cons 172352901701 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 30474883896 (cons 0 0 (cons 31805735748 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 5977908057 0 (cons 0 0 (cons 0 7352782256 nil)))) <|
  .cons 1 5 (cons 3361524718 0 (cons 0 0 (cons 20687234478 0 (cons 0 0 (cons 0 26210188070 nil))))) <|
  .cons 1 6 (cons 0 0 (cons 0 32792745686 (cons 0 0 (cons 24118795169 0 nil)))) <|
  .cons 1 7 (cons 28251636624 0 (cons 0 0 (cons 8343145948 0 (cons 0 0 (cons 0 25244907363 nil))))) <|
  .cons 1 8 (cons 0 0 (cons 0 64446514518 (cons 0 0 (cons 55721006117 0 nil)))) <|
  .cons 1 9 (cons 31243199121 0 (cons 0 0 (cons 4382339828 0 (cons 0 0 (cons 0 46321960241 nil))))) <|
  .cons 1 10 (cons 0 37566560399 (cons 0 0 (cons 0 2120465472 (cons 0 0 (cons 30174636795 0 nil))))) <|
  .cons 1 11 (cons 0 0 (cons 40830143730 0 (cons 0 0 (cons 0 24356572840 nil)))) <|
  .cons 1 12 (cons 0 2464295872 (cons 0 0 (cons 8658640777 0 (cons 0 0 (cons 563540679 0 nil))))) <|
  .cons 1 13 (cons 0 0 (cons 0 1651769627 (cons 0 0 (cons 0 26209568846 nil)))) <|
  .cons 1 14 (cons 0 1028553805 (cons 0 0 (cons 0 7995271169 (cons 0 0 (cons 32264202626 0 nil))))) <|
  .cons 1 15 (cons 0 0 (cons 17041399552 0 (cons 0 0 (cons 0 15339111339 nil)))) <|
  .cons 1 16 (cons 0 0 (cons 12674825412 0 (cons 0 0 (cons 3801378247 0 nil)))) <|
  .cons 1 17 (cons 0 2574460767 (cons 0 0 (cons 0 3159257803 (cons 0 0 (cons 0 68143804272 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 277108541632 0 (cons 0 0 (cons 0 108180432136 nil)))) <|
  .cons 2 4 (cons 9640265296 0 (cons 0 0 (cons 0 46316334741 (cons 0 0 (cons 44508506574 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 6228852717 (cons 0 0 (cons 6607591258 0 nil)))) <|
  .cons 2 6 (cons 11781395443 0 (cons 0 0 (cons 0 10423539269 (cons 0 0 (cons 8564522464 0 nil))))) <|
  .cons 2 7 (cons 0 0 (cons 0 48826953376 (cons 0 0 (cons 42314582737 0 nil)))) <|
  .cons 2 8 (cons 22165175004 0 (cons 0 0 (cons 0 28672059157 (cons 0 0 (cons 15035581643 0 nil))))) <|
  .cons 2 9 (cons 0 0 (cons 0 71381594175 (cons 0 0 (cons 107334492778 0 nil)))) <|
  .cons 2 10 (cons 0 0 (cons 72146615700 0 (cons 0 0 (cons 0 73493680797 nil)))) <|
  .cons 2 11 (cons 6329210756 0 (cons 0 0 (cons 0 92472496992 (cons 0 0 (cons 69671937246 0 nil))))) <|
  .cons 2 12 (cons 0 0 (cons 2959722157 0 (cons 0 0 (cons 0 7664690822 nil)))) <|
  .cons 2 13 (cons 5627035735 0 (cons 0 0 (cons 0 8789846834 (cons 0 0 (cons 26149471925 0 nil))))) <|
  .cons 2 14 (cons 0 0 (cons 27202031914 0 (cons 0 0 (cons 0 51328229625 nil)))) <|
  .cons 2 15 (cons 532749236 0 (cons 0 0 (cons 0 3701130844 (cons 0 0 (cons 374828055 0 nil))))) <|
  .cons 2 16 (cons 6673040958 0 (cons 0 0 (cons 0 39411770286 (cons 0 0 (cons 18017848671 0 nil))))) <|
  .cons 2 17 (cons 0 0 (cons 0 61267428546 (cons 0 0 (cons 134348902993 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 277108541632 0 (cons 0 0 (cons 0 108180432136 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 6228852717 0 (cons 0 0 (cons 0 6607591258 nil)))) <|
  .cons 3 5 (cons 9640265296 0 (cons 0 0 (cons 0 46316334741 (cons 0 0 (cons 44508506574 0 nil))))) <|
  .cons 3 6 (cons 0 0 (cons 48826953376 0 (cons 0 0 (cons 0 42314582737 nil)))) <|
  .cons 3 7 (cons 11781395443 0 (cons 0 0 (cons 0 10423539269 (cons 0 0 (cons 8564522464 0 nil))))) <|
  .cons 3 8 (cons 0 0 (cons 71381594175 0 (cons 0 0 (cons 0 107334492778 nil)))) <|
  .cons 3 9 (cons 22165175004 0 (cons 0 0 (cons 0 28672059157 (cons 0 0 (cons 15035581643 0 nil))))) <|
  .cons 3 10 (cons 0 6329210756 (cons 0 0 (cons 92472496992 0 (cons 0 0 (cons 0 69671937246 nil))))) <|
  .cons 3 11 (cons 0 0 (cons 72146615700 0 (cons 0 0 (cons 0 73493680797 nil)))) <|
  .cons 3 12 (cons 0 5627035735 (cons 0 0 (cons 8789846834 0 (cons 0 0 (cons 0 26149471925 nil))))) <|
  .cons 3 13 (cons 0 0 (cons 2959722157 0 (cons 0 0 (cons 0 7664690822 nil)))) <|
  .cons 3 14 (cons 0 532749236 (cons 0 0 (cons 3701130844 0 (cons 0 0 (cons 0 374828055 nil))))) <|
  .cons 3 15 (cons 0 0 (cons 27202031914 0 (cons 0 0 (cons 0 51328229625 nil)))) <|
  .cons 3 16 (cons 0 0 (cons 61267428546 0 (cons 0 0 (cons 0 134348902993 nil)))) <|
  .cons 3 17 (cons 6673040958 0 (cons 0 0 (cons 0 39411770286 (cons 0 0 (cons 18017848671 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 113360316242 0 (cons 0 0 (cons 0 74958272928 nil)))) <|
  .cons 4 6 (cons 0 0 (cons 0 4819233514 (cons 0 0 (cons 0 4784296394 nil)))) <|
  .cons 4 7 (cons 3742426645 0 (cons 0 0 (cons 25162037426 0 (cons 0 0 (cons 0 41593272841 nil))))) <|
  .cons 4 8 (cons 0 0 (cons 0 79224732998 (cons 0 0 (cons 112408914066 0 nil)))) <|
  .cons 4 9 (cons 16010891718 0 (cons 0 0 (cons 0 79489451162 (cons 0 0 (cons 75117626028 0 nil))))) <|
  .cons 4 10 (cons 0 56917539955 (cons 0 0 (cons 177006218483 0 (cons 0 0 (cons 0 134934938478 nil))))) <|
  .cons 4 11 (cons 0 0 (cons 47797384015 0 (cons 0 0 (cons 0 66496552614 nil)))) <|
  .cons 4 12 (cons 17745874401 0 (cons 0 0 (cons 0 49248943121 (cons 0 0 (cons 36928086370 0 nil))))) <|
  .cons 4 13 (cons 0 0 (cons 426421761 0 (cons 0 0 (cons 211261274 0 nil)))) <|
  .cons 4 14 (cons 6687682259 0 (cons 0 0 (cons 0 26787907693 (cons 0 0 (cons 18884250951 0 nil))))) <|
  .cons 4 15 (cons 0 0 (cons 0 9476014644 (cons 0 0 (cons 13790199816 0 nil)))) <|
  .cons 4 16 (cons 0 0 (cons 3663180257 0 (cons 0 0 (cons 0 844909207 nil)))) <|
  .cons 4 17 (cons 0 29420240271 (cons 0 0 (cons 116923308356 0 (cons 0 0 (cons 0 94260614745 nil))))) <|
  .cons 5 5 (cons 0 0 (cons 113360316242 0 (cons 0 0 (cons 0 74958272928 nil)))) <|
  .cons 5 6 (cons 0 3742426645 (cons 0 0 (cons 0 25162037426 (cons 0 0 (cons 41593272841 0 nil))))) <|
  .cons 5 7 (cons 0 0 (cons 0 4819233514 (cons 0 0 (cons 0 4784296394 nil)))) <|
  .cons 5 8 (cons 0 16010891718 (cons 0 0 (cons 79489451162 0 (cons 0 0 (cons 0 75117626028 nil))))) <|
  .cons 5 9 (cons 0 0 (cons 0 79224732998 (cons 0 0 (cons 112408914066 0 nil)))) <|
  .cons 5 10 (cons 0 0 (cons 0 47797384015 (cons 0 0 (cons 66496552614 0 nil)))) <|
  .cons 5 11 (cons 0 56917539955 (cons 0 0 (cons 177006218483 0 (cons 0 0 (cons 0 134934938478 nil))))) <|
  .cons 5 12 (cons 0 0 (cons 0 426421761 (cons 0 0 (cons 0 211261274 nil)))) <|
  .cons 5 13 (cons 17745874401 0 (cons 0 0 (cons 0 49248943121 (cons 0 0 (cons 36928086370 0 nil))))) <|
  .cons 5 14 (cons 0 0 (cons 9476014644 0 (cons 0 0 (cons 0 13790199816 nil)))) <|
  .cons 5 15 (cons 6687682259 0 (cons 0 0 (cons 0 26787907693 (cons 0 0 (cons 18884250951 0 nil))))) <|
  .cons 5 16 (cons 29420240271 0 (cons 0 0 (cons 0 116923308356 (cons 0 0 (cons 94260614745 0 nil))))) <|
  .cons 5 17 (cons 0 0 (cons 3663180257 0 (cons 0 0 (cons 0 844909207 nil)))) <|
  .cons 6 6 (cons 0 0 (cons 100166644923 0 (cons 0 0 (cons 10202542927 0 nil)))) <|
  .cons 6 8 (cons 0 0 (cons 0 110231878787 (cons 0 0 (cons 115291389384 0 nil)))) <|
  .cons 6 9 (cons 37894992390 0 (cons 0 0 (cons 184598584119 0 (cons 0 0 (cons 0 56467154581 nil))))) <|
  .cons 6 10 (cons 13006851817 0 (cons 0 0 (cons 389526485992 0 (cons 0 0 (cons 0 128266680586 nil))))) <|
  .cons 6 11 (cons 0 0 (cons 0 16785308033 (cons 0 0 (cons 13713295776 0 nil)))) <|
  .cons 6 12 (cons 4241328474 0 (cons 0 0 (cons 43352729625 0 (cons 0 0 (cons 0 23445790573 nil))))) <|
  .cons 6 13 (cons 0 0 (cons 0 6863858690 (cons 0 0 (cons 9284664926 0 nil)))) <|
  .cons 6 14 (cons 2091377819 0 (cons 0 0 (cons 7824193755 0 (cons 0 0 (cons 0 6749871865 nil))))) <|
  .cons 6 15 (cons 0 0 (cons 28621493487 0 (cons 0 0 (cons 0 12205922468 nil)))) <|
  .cons 6 16 (cons 0 0 (cons 84656872855 0 (cons 0 0 (cons 0 22204960418 nil)))) <|
  .cons 6 17 (cons 0 2442438252 (cons 0 0 (cons 0 18767269474 (cons 0 0 (cons 24341485564 0 nil))))) <|
  .cons 7 7 (cons 0 0 (cons 100166644923 0 (cons 0 0 (cons 10202542927 0 nil)))) <|
  .cons 7 8 (cons 0 37894992390 (cons 0 0 (cons 0 184598584119 (cons 0 0 (cons 56467154581 0 nil))))) <|
  .cons 7 9 (cons 0 0 (cons 0 110231878787 (cons 0 0 (cons 115291389384 0 nil)))) <|
  .cons 7 10 (cons 0 0 (cons 16785308033 0 (cons 0 0 (cons 0 13713295776 nil)))) <|
  .cons 7 11 (cons 13006851817 0 (cons 0 0 (cons 389526485992 0 (cons 0 0 (cons 0 128266680586 nil))))) <|
  .cons 7 12 (cons 0 0 (cons 6863858690 0 (cons 0 0 (cons 0 9284664926 nil)))) <|
  .cons 7 13 (cons 4241328474 0 (cons 0 0 (cons 43352729625 0 (cons 0 0 (cons 0 23445790573 nil))))) <|
  .cons 7 14 (cons 0 0 (cons 0 28621493487 (cons 0 0 (cons 12205922468 0 nil)))) <|
  .cons 7 15 (cons 2091377819 0 (cons 0 0 (cons 7824193755 0 (cons 0 0 (cons 0 6749871865 nil))))) <|
  .cons 7 16 (cons 2442438252 0 (cons 0 0 (cons 18767269474 0 (cons 0 0 (cons 0 24341485564 nil))))) <|
  .cons 7 17 (cons 0 0 (cons 84656872855 0 (cons 0 0 (cons 0 22204960418 nil)))) <|
  .cons 8 8 (cons 0 0 (cons 300987598389 0 (cons 0 0 (cons 0 153958626548 nil)))) <|
  .cons 8 10 (cons 0 154291373924 (cons 0 0 (cons 286314454236 0 (cons 0 0 (cons 0 68421394080 nil))))) <|
  .cons 8 11 (cons 0 0 (cons 0 190073372884 (cons 0 0 (cons 0 66521276832 nil)))) <|
  .cons 8 12 (cons 0 5878075008 (cons 0 0 (cons 101248430720 0 (cons 0 0 (cons 0 100527963250 nil))))) <|
  .cons 8 13 (cons 0 0 (cons 12041715025 0 (cons 0 0 (cons 0 38769954001 nil)))) <|
  .cons 8 14 (cons 0 3106825039 (cons 0 0 (cons 0 4947102512 (cons 0 0 (cons 36984991768 0 nil))))) <|
  .cons 8 15 (cons 0 0 (cons 56848758938 0 (cons 0 0 (cons 0 79380555350 nil)))) <|
  .cons 8 16 (cons 0 0 (cons 165379357773 0 (cons 0 0 (cons 0 230537331702 nil)))) <|
  .cons 8 17 (cons 14403604238 0 (cons 0 0 (cons 7578019085 0 (cons 0 0 (cons 0 117195319437 nil))))) <|
  .cons 9 9 (cons 0 0 (cons 300987598389 0 (cons 0 0 (cons 0 153958626548 nil)))) <|
  .cons 9 10 (cons 0 0 (cons 190073372884 0 (cons 0 0 (cons 66521276832 0 nil)))) <|
  .cons 9 11 (cons 0 154291373924 (cons 0 0 (cons 286314454236 0 (cons 0 0 (cons 0 68421394080 nil))))) <|
  .cons 9 12 (cons 0 0 (cons 0 12041715025 (cons 0 0 (cons 38769954001 0 nil)))) <|
  .cons 9 13 (cons 0 5878075008 (cons 0 0 (cons 101248430720 0 (cons 0 0 (cons 0 100527963250 nil))))) <|
  .cons 9 14 (cons 0 0 (cons 0 56848758938 (cons 0 0 (cons 79380555350 0 nil)))) <|
  .cons 9 15 (cons 0 3106825039 (cons 0 0 (cons 0 4947102512 (cons 0 0 (cons 36984991768 0 nil))))) <|
  .cons 9 16 (cons 0 14403604238 (cons 0 0 (cons 0 7578019085 (cons 0 0 (cons 117195319437 0 nil))))) <|
  .cons 9 17 (cons 0 0 (cons 165379357773 0 (cons 0 0 (cons 0 230537331702 nil)))) <|
  .cons 10 10 (cons 0 0 (cons 351298916390 0 (cons 0 0 (cons 0 40578076790 nil)))) <|
  .cons 10 12 (cons 0 0 (cons 48340065775 0 (cons 0 0 (cons 0 18999586993 nil)))) <|
  .cons 10 13 (cons 0 23080617963 (cons 0 0 (cons 0 5160346033 (cons 0 0 (cons 37519882683 0 nil))))) <|
  .cons 10 14 (cons 0 0 (cons 65932939984 0 (cons 0 0 (cons 0 76876227669 nil)))) <|
  .cons 10 15 (cons 0 12579179215 (cons 0 0 (cons 88512561230 0 (cons 0 0 (cons 0 55165342576 nil))))) <|
  .cons 10 16 (cons 0 41431800825 (cons 0 0 (cons 328432160175 0 (cons 0 0 (cons 0 201135884842 nil))))) <|
  .cons 10 17 (cons 0 0 (cons 0 178925255418 (cons 0 0 (cons 229514519913 0 nil)))) <|
  .cons 11 11 (cons 0 0 (cons 351298916390 0 (cons 0 0 (cons 0 40578076790 nil)))) <|
  .cons 11 12 (cons 23080617963 0 (cons 0 0 (cons 5160346033 0 (cons 0 0 (cons 0 37519882683 nil))))) <|
  .cons 11 13 (cons 0 0 (cons 48340065775 0 (cons 0 0 (cons 0 18999586993 nil)))) <|
  .cons 11 14 (cons 12579179215 0 (cons 0 0 (cons 0 88512561230 (cons 0 0 (cons 55165342576 0 nil))))) <|
  .cons 11 15 (cons 0 0 (cons 65932939984 0 (cons 0 0 (cons 0 76876227669 nil)))) <|
  .cons 11 16 (cons 0 0 (cons 178925255418 0 (cons 0 0 (cons 0 229514519913 nil)))) <|
  .cons 11 17 (cons 0 41431800825 (cons 0 0 (cons 328432160175 0 (cons 0 0 (cons 0 201135884842 nil))))) <|
  .cons 12 12 (cons 0 0 (cons 42834695533 0 (cons 0 0 (cons 0 20243137109 nil)))) <|
  .cons 12 14 (cons 0 0 (cons 0 34839881093 (cons 0 0 (cons 36010203867 0 nil)))) <|
  .cons 12 15 (cons 20426545982 0 (cons 0 0 (cons 63517638104 0 (cons 0 0 (cons 0 49817644666 nil))))) <|
  .cons 12 16 (cons 65767766609 0 (cons 0 0 (cons 158104309894 0 (cons 0 0 (cons 0 107969427264 nil))))) <|
  .cons 12 17 (cons 0 0 (cons 0 22626525011 (cons 0 0 (cons 22504473270 0 nil)))) <|
  .cons 13 13 (cons 0 0 (cons 42834695533 0 (cons 0 0 (cons 0 20243137109 nil)))) <|
  .cons 13 14 (cons 0 20426545982 (cons 0 0 (cons 0 63517638104 (cons 0 0 (cons 49817644666 0 nil))))) <|
  .cons 13 15 (cons 0 0 (cons 0 34839881093 (cons 0 0 (cons 36010203867 0 nil)))) <|
  .cons 13 16 (cons 0 0 (cons 22626525011 0 (cons 0 0 (cons 0 22504473270 nil)))) <|
  .cons 13 17 (cons 65767766609 0 (cons 0 0 (cons 158104309894 0 (cons 0 0 (cons 0 107969427264 nil))))) <|
  .cons 14 14 (cons 0 0 (cons 117505767476 0 (cons 0 0 (cons 0 3033605758 nil)))) <|
  .cons 14 16 (cons 91393014114 0 (cons 0 0 (cons 0 245244559946 (cons 0 0 (cons 162808864438 0 nil))))) <|
  .cons 14 17 (cons 0 0 (cons 0 273254516415 (cons 0 0 (cons 177274376442 0 nil)))) <|
  .cons 15 15 (cons 0 0 (cons 117505767476 0 (cons 0 0 (cons 0 3033605758 nil)))) <|
  .cons 15 16 (cons 0 0 (cons 273254516415 0 (cons 0 0 (cons 0 177274376442 nil)))) <|
  .cons 15 17 (cons 91393014114 0 (cons 0 0 (cons 0 245244559946 (cons 0 0 (cons 162808864438 0 nil))))) <|
  .cons 16 16 (cons 0 0 (cons 466971354646 0 (cons 0 0 (cons 0 201161111389 nil)))) <|
  .cons 17 17 (cons 0 0 (cons 466971354646 0 (cons 0 0 (cons 0 201161111389 nil)))) <|
  .nil

theorem checkB10 : check18 64 15 324000000000 1 3 0 5 10 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
    [true, false, true, false, false, true, false, true, false, true, true, false, true, false, true, false, false, true]
    ⟨(cons 4494681000 0 (cons 0 0 (cons 0 17978724000 (cons 0 0 (cons 26968086000 0 (cons 0 0 (cons 0 17978724000 (cons 0 0 (cons 4494681000 0 nil))))))))), (cons 80952129000 0 (cons 0 0 (cons 0 161904258000 (cons 0 0 (cons 80952129000 0 nil))))), (cons 40452129000 0 (cons 0 0 (cons 0 80904258000 (cons 0 0 (cons 40452129000 0 nil))))), nil, (cons 319140000000 0 (cons 0 0 (cons 0 957420000000 (cons 0 0 (cons 957420000000 0 (cons 0 0 (cons 0 319140000000 nil)))))))⟩
    ⟨(cons 33989362000 0 (cons 0 0 (cons 0 135957448000 (cons 0 0 (cons 203936172000 0 (cons 0 0 (cons 0 135957448000 (cons 0 0 (cons 33989362000 0 nil))))))))), (cons 386904258000 0 (cons 0 0 (cons 0 773808516000 (cons 0 0 (cons 386904258000 0 nil))))), (cons 530904258000 0 (cons 0 0 (cons 0 1061808516000 (cons 0 0 (cons 530904258000 0 nil))))), (cons 270000000000 0 (cons 0 0 (cons 0 540000000000 (cons 0 0 (cons 270000000000 0 nil))))), (cons 638280000000 0 (cons 0 0 (cons 0 1914840000000 (cons 0 0 (cons 1914840000000 0 (cons 0 0 (cons 0 638280000000 nil)))))))⟩
    ⟨(cons 98570079280 0 (cons 0 0 (cons 0 441147355870 (cons 0 0 (cons 831004777770 0 (cons 0 0 (cons 0 897346177690 (cons 0 0 (cons 652331275660 0 (cons 0 0 (cons 0 335725865370 (cons 0 0 (cons 105712305930 0 (cons 0 0 (cons 0 13399039710 nil))))))))))))))), (cons 1061904258000 0 (cons 0 0 (cons 0 2123808516000 (cons 0 0 (cons 1061904258000 0 nil))))), (cons 1787130713520 0 (cons 0 0 (cons 0 3996064775790 (cons 0 0 (cons 3099782734830 0 (cons 0 0 (cons 0 1480485353760 (cons 0 0 (cons 710228038590 0 (cons 0 0 (cons 0 120591357390 nil))))))))))), (cons 540000000000 0 (cons 0 0 (cons 0 1080000000000 (cons 0 0 (cons 540000000000 0 nil))))), (cons 638280000000 0 (cons 0 0 (cons 0 1914840000000 (cons 0 0 (cons 1914840000000 0 (cons 0 0 (cons 0 638280000000 nil)))))))⟩
    (cons 0 0 (cons 0 88682304060 (cons 0 0 (cons 474945637320 0 (cons 0 0 (cons 0 1049071795380 (cons 0 0 (cons 1225055059200 0 (cons 0 0 (cons 0 804534387300 (cons 0 0 (cons 292134585960 0 (cons 0 0 (cons 0 54424965420 (cons 0 0 (cons 4578169680 0 nil)))))))))))))))) (cons 0 0 (cons 0 798140736540 (cons 0 0 (cons 2678229262800 0 (cons 0 0 (cons 0 3287046896280 (cons 0 0 (cons 1773172477440 0 (cons 0 0 (cons 0 407417634540 (cons 0 0 (cons 41203527120 0 nil)))))))))))) (cons 0 30480348654 (cons 0 0 (cons 305172502803 0 (cons 0 0 (cons 0 820005443460 (cons 0 0 (cons 947580482961 0 (cons 0 0 (cons 0 515797908318 (cons 0 0 (cons 124465041477 0 (cons 0 0 (cons 0 9503648784 (cons 0 0 (cons 0 1430678025 nil)))))))))))))))
    certB10 = true := by decide +kernel

theorem triple : ∀ u₀ v₀ o₀ u₁ v₁ o₁ u₂ v₂ o₂, IsMode (1) 0 u₀ v₀ o₀ → IsMode (1) (5 / 3) u₁ v₁ o₁ → IsMode (1) (2 * (5 / 3)) u₂ v₂ o₂ →
    0 ≤ ∫ y in (-1 : ℝ)..1, (dens (25 / 591) (1 / 20000) (fun _ => 1) (fun _ => 0) (1) 0 u₀ v₀ o₀ y / 2 + dens (25 / 591) (1 / 20000) (fun _ => 1) (fun _ => 0) (1) (5 / 3) u₁ v₁ o₁ y +
      dens (25 / 591) (1 / 20000) (fun _ => 1) (fun y => 371 / 4000 * Roll.σ y) (1) (2 * (5 / 3)) u₂ v₂ o₂ y - link (fun y => 371 / 4000 * Roll.R₁ y) (fun y => 371 / 4000 * Roll.B y) v₀ o₀ v₁ o₁ y -
      link (fun y => 371 / 4000 * Roll.R₁ y) (fun y => 371 / 4000 * Roll.B y) v₁ o₁ v₂ o₂ y) := by
  intro u₀ v₀ o₀ u₁ v₁ o₁ u₂ v₂ o₂ h₀ h₁ h₂
  exact three_modes_nonneg h₀ h₁ h₂ (d := 3) (by norm_num) checkB10 (N := 1914840000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring⟩
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring⟩
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring⟩
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring⟩

end ShearStability.Cert.BoxB
