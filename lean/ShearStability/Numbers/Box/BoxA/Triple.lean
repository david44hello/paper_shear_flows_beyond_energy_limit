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

namespace ShearStability.Cert.BoxA

open Row

noncomputable def certB10 : Form :=
  .cons 0 0 (cons 0 0 (cons 188700243198921 0 (cons 0 0 (cons 0 31709637887687 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 199299120339537 (cons 0 0 (cons 203001703070933 0 nil)))) <|
  .cons 0 3 (cons 897462575968955 0 (cons 0 0 (cons 2443715504994124 0 (cons 0 0 (cons 0 1449094978276206 nil))))) <|
  .cons 0 4 (cons 0 57239239455790 (cons 0 0 (cons 368669966504101 0 (cons 0 0 (cons 0 349146420596439 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 115700733090498 0 (cons 0 0 (cons 0 118971284793405 nil)))) <|
  .cons 0 6 (cons 34769714089547 0 (cons 0 0 (cons 13541902557716 0 (cons 0 0 (cons 0 32913573233652 nil))))) <|
  .cons 0 7 (cons 0 0 (cons 48939694784308 0 (cons 0 0 (cons 0 38594187795808 nil)))) <|
  .cons 0 8 (cons 219839014473975 0 (cons 0 0 (cons 329354431318515 0 (cons 0 0 (cons 0 652917585242862 nil))))) <|
  .cons 0 9 (cons 0 0 (cons 567823833785309 0 (cons 0 0 (cons 0 465323717033134 nil)))) <|
  .cons 0 10 (cons 0 0 (cons 354096240419269 0 (cons 0 0 (cons 0 200897334671060 nil)))) <|
  .cons 0 11 (cons 430616142866187 0 (cons 0 0 (cons 0 84663214935241 (cons 0 0 (cons 0 259512477430060 nil))))) <|
  .cons 0 12 (cons 0 0 (cons 8480129309546 0 (cons 0 0 (cons 0 69629351618203 nil)))) <|
  .cons 0 13 (cons 3919538586650 0 (cons 0 0 (cons 0 26441094612454 (cons 0 0 (cons 12169187954999 0 nil))))) <|
  .cons 0 14 (cons 0 0 (cons 230205539341679 0 (cons 0 0 (cons 0 226183361736518 nil)))) <|
  .cons 0 15 (cons 49456040980911 0 (cons 0 0 (cons 82400436387964 0 (cons 0 0 (cons 0 539672518302634 nil))))) <|
  .cons 0 16 (cons 0 5224371947176 (cons 0 0 (cons 137948053042570 0 (cons 0 0 (cons 0 1279660550177756 nil))))) <|
  .cons 0 17 (cons 0 0 (cons 0 183555608190602 (cons 0 0 (cons 22356086149800 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 188700243198921 0 (cons 0 0 (cons 0 31709637887687 nil)))) <|
  .cons 1 2 (cons 0 897462575968955 (cons 0 0 (cons 0 2443715504994124 (cons 0 0 (cons 1449094978276206 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 199299120339537 (cons 0 0 (cons 203001703070933 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 0 115700733090498 (cons 0 0 (cons 118971284793405 0 nil)))) <|
  .cons 1 5 (cons 0 57239239455790 (cons 0 0 (cons 368669966504101 0 (cons 0 0 (cons 0 349146420596439 nil))))) <|
  .cons 1 6 (cons 0 0 (cons 0 48939694784308 (cons 0 0 (cons 38594187795808 0 nil)))) <|
  .cons 1 7 (cons 34769714089547 0 (cons 0 0 (cons 13541902557716 0 (cons 0 0 (cons 0 32913573233652 nil))))) <|
  .cons 1 8 (cons 0 0 (cons 0 567823833785309 (cons 0 0 (cons 465323717033134 0 nil)))) <|
  .cons 1 9 (cons 219839014473975 0 (cons 0 0 (cons 329354431318515 0 (cons 0 0 (cons 0 652917585242862 nil))))) <|
  .cons 1 10 (cons 0 430616142866187 (cons 0 0 (cons 84663214935241 0 (cons 0 0 (cons 259512477430060 0 nil))))) <|
  .cons 1 11 (cons 0 0 (cons 354096240419269 0 (cons 0 0 (cons 0 200897334671060 nil)))) <|
  .cons 1 12 (cons 0 3919538586650 (cons 0 0 (cons 26441094612454 0 (cons 0 0 (cons 0 12169187954999 nil))))) <|
  .cons 1 13 (cons 0 0 (cons 8480129309546 0 (cons 0 0 (cons 0 69629351618203 nil)))) <|
  .cons 1 14 (cons 0 49456040980911 (cons 0 0 (cons 0 82400436387964 (cons 0 0 (cons 539672518302634 0 nil))))) <|
  .cons 1 15 (cons 0 0 (cons 230205539341679 0 (cons 0 0 (cons 0 226183361736518 nil)))) <|
  .cons 1 16 (cons 0 0 (cons 183555608190602 0 (cons 0 0 (cons 0 22356086149800 nil)))) <|
  .cons 1 17 (cons 0 5224371947176 (cons 0 0 (cons 137948053042570 0 (cons 0 0 (cons 0 1279660550177756 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 16979565313854656 0 (cons 0 0 (cons 0 7475449691343951 nil)))) <|
  .cons 2 4 (cons 658500964750576 0 (cons 0 0 (cons 0 2135054126050173 (cons 0 0 (cons 1519302165659921 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 209712248545811 (cons 0 0 (cons 78028751436230 0 nil)))) <|
  .cons 2 6 (cons 84886912504307 0 (cons 0 0 (cons 104101275329309 0 (cons 0 0 (cons 0 79647610068679 nil))))) <|
  .cons 2 7 (cons 0 0 (cons 0 509081760556255 (cons 0 0 (cons 437243518483873 0 nil)))) <|
  .cons 2 8 (cons 1023812689952015 0 (cons 0 0 (cons 0 447321008363216 (cons 0 0 (cons 734216478268098 0 nil))))) <|
  .cons 2 9 (cons 0 0 (cons 0 5427579854595172 (cons 0 0 (cons 8376111185987603 0 nil)))) <|
  .cons 2 10 (cons 0 0 (cons 6701418871422135 0 (cons 0 0 (cons 0 7057903119853151 nil)))) <|
  .cons 2 11 (cons 744544300954352 0 (cons 0 0 (cons 0 8301412164957026 (cons 0 0 (cons 6817783038302368 0 nil))))) <|
  .cons 2 12 (cons 0 0 (cons 81370573228937 0 (cons 0 0 (cons 0 144478907592127 nil)))) <|
  .cons 2 13 (cons 89232774560286 0 (cons 0 0 (cons 0 197475011901194 (cons 0 0 (cons 501957845382552 0 nil))))) <|
  .cons 2 14 (cons 0 0 (cons 3468691712465602 0 (cons 0 0 (cons 0 6578450586908854 nil)))) <|
  .cons 2 15 (cons 446948137784910 0 (cons 0 0 (cons 0 503973449454746 (cons 0 0 (cons 0 136358522441910 nil))))) <|
  .cons 2 16 (cons 183994905218274 0 (cons 0 0 (cons 0 1503947748882694 (cons 0 0 (cons 0 23851340692447 nil))))) <|
  .cons 2 17 (cons 0 0 (cons 0 6881228314719520 (cons 0 0 (cons 15561127247003976 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 16979565313854656 0 (cons 0 0 (cons 0 7475449691343951 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 209712248545811 0 (cons 0 0 (cons 0 78028751436230 nil)))) <|
  .cons 3 5 (cons 658500964750576 0 (cons 0 0 (cons 0 2135054126050173 (cons 0 0 (cons 1519302165659921 0 nil))))) <|
  .cons 3 6 (cons 0 0 (cons 509081760556255 0 (cons 0 0 (cons 0 437243518483873 nil)))) <|
  .cons 3 7 (cons 84886912504307 0 (cons 0 0 (cons 104101275329309 0 (cons 0 0 (cons 0 79647610068679 nil))))) <|
  .cons 3 8 (cons 0 0 (cons 5427579854595172 0 (cons 0 0 (cons 0 8376111185987603 nil)))) <|
  .cons 3 9 (cons 1023812689952015 0 (cons 0 0 (cons 0 447321008363216 (cons 0 0 (cons 734216478268098 0 nil))))) <|
  .cons 3 10 (cons 0 744544300954352 (cons 0 0 (cons 8301412164957026 0 (cons 0 0 (cons 0 6817783038302368 nil))))) <|
  .cons 3 11 (cons 0 0 (cons 6701418871422135 0 (cons 0 0 (cons 0 7057903119853151 nil)))) <|
  .cons 3 12 (cons 0 89232774560286 (cons 0 0 (cons 197475011901194 0 (cons 0 0 (cons 0 501957845382552 nil))))) <|
  .cons 3 13 (cons 0 0 (cons 81370573228937 0 (cons 0 0 (cons 0 144478907592127 nil)))) <|
  .cons 3 14 (cons 0 446948137784910 (cons 0 0 (cons 503973449454746 0 (cons 0 0 (cons 136358522441910 0 nil))))) <|
  .cons 3 15 (cons 0 0 (cons 3468691712465602 0 (cons 0 0 (cons 0 6578450586908854 nil)))) <|
  .cons 3 16 (cons 0 0 (cons 6881228314719520 0 (cons 0 0 (cons 0 15561127247003976 nil)))) <|
  .cons 3 17 (cons 183994905218274 0 (cons 0 0 (cons 0 1503947748882694 (cons 0 0 (cons 0 23851340692447 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 6967697169914875 0 (cons 0 0 (cons 0 4487370941727298 nil)))) <|
  .cons 4 6 (cons 0 0 (cons 157148811725937 0 (cons 0 0 (cons 0 267500034969577 nil)))) <|
  .cons 4 7 (cons 37680653224324 0 (cons 0 0 (cons 361481887707410 0 (cons 0 0 (cons 0 557337977413351 nil))))) <|
  .cons 4 8 (cons 0 0 (cons 0 5444105118729602 (cons 0 0 (cons 7891967477338824 0 nil)))) <|
  .cons 4 9 (cons 1969109384535342 0 (cons 0 0 (cons 0 4409959731814690 (cons 0 0 (cons 2780174953122049 0 nil))))) <|
  .cons 4 10 (cons 0 3411372492887556 (cons 0 0 (cons 12254709446855758 0 (cons 0 0 (cons 0 9967155005511324 nil))))) <|
  .cons 4 11 (cons 0 0 (cons 3379874586235168 0 (cons 0 0 (cons 0 4661732943837310 nil)))) <|
  .cons 4 12 (cons 127795108024611 0 (cons 0 0 (cons 0 356970496502037 (cons 0 0 (cons 246344841574001 0 nil))))) <|
  .cons 4 13 (cons 0 0 (cons 0 31355350152268 (cons 0 0 (cons 18267829313115 0 nil)))) <|
  .cons 4 14 (cons 426914032504998 0 (cons 0 0 (cons 0 687759985241638 (cons 0 0 (cons 0 121247100593304 nil))))) <|
  .cons 4 15 (cons 0 0 (cons 0 434781745813127 (cons 0 0 (cons 698355621716287 0 nil)))) <|
  .cons 4 16 (cons 0 0 (cons 0 70270522811234 (cons 0 0 (cons 201760925126754 0 nil)))) <|
  .cons 4 17 (cons 0 1664413235393103 (cons 0 0 (cons 4961650178514754 0 (cons 0 0 (cons 0 3037219770148666 nil))))) <|
  .cons 5 5 (cons 0 0 (cons 6967697169914875 0 (cons 0 0 (cons 0 4487370941727298 nil)))) <|
  .cons 5 6 (cons 0 37680653224324 (cons 0 0 (cons 0 361481887707410 (cons 0 0 (cons 557337977413351 0 nil))))) <|
  .cons 5 7 (cons 0 0 (cons 157148811725937 0 (cons 0 0 (cons 0 267500034969577 nil)))) <|
  .cons 5 8 (cons 0 1969109384535342 (cons 0 0 (cons 4409959731814690 0 (cons 0 0 (cons 0 2780174953122049 nil))))) <|
  .cons 5 9 (cons 0 0 (cons 0 5444105118729602 (cons 0 0 (cons 7891967477338824 0 nil)))) <|
  .cons 5 10 (cons 0 0 (cons 0 3379874586235168 (cons 0 0 (cons 4661732943837310 0 nil)))) <|
  .cons 5 11 (cons 0 3411372492887556 (cons 0 0 (cons 12254709446855758 0 (cons 0 0 (cons 0 9967155005511324 nil))))) <|
  .cons 5 12 (cons 0 0 (cons 31355350152268 0 (cons 0 0 (cons 0 18267829313115 nil)))) <|
  .cons 5 13 (cons 127795108024611 0 (cons 0 0 (cons 0 356970496502037 (cons 0 0 (cons 246344841574001 0 nil))))) <|
  .cons 5 14 (cons 0 0 (cons 434781745813127 0 (cons 0 0 (cons 0 698355621716287 nil)))) <|
  .cons 5 15 (cons 426914032504998 0 (cons 0 0 (cons 0 687759985241638 (cons 0 0 (cons 0 121247100593304 nil))))) <|
  .cons 5 16 (cons 1664413235393103 0 (cons 0 0 (cons 0 4961650178514754 (cons 0 0 (cons 3037219770148666 0 nil))))) <|
  .cons 5 17 (cons 0 0 (cons 0 70270522811234 (cons 0 0 (cons 201760925126754 0 nil)))) <|
  .cons 6 6 (cons 0 0 (cons 137319318180899 0 (cons 0 0 (cons 0 26707421817932 nil)))) <|
  .cons 6 8 (cons 0 0 (cons 0 606229569497163 (cons 0 0 (cons 648315230019838 0 nil)))) <|
  .cons 6 9 (cons 397494676900959 0 (cons 0 0 (cons 1645928425934300 0 (cons 0 0 (cons 0 757514501035811 nil))))) <|
  .cons 6 10 (cons 205342973924300 0 (cons 0 0 (cons 2796579218526487 0 (cons 0 0 (cons 0 1047966433386392 nil))))) <|
  .cons 6 11 (cons 0 0 (cons 66408401048469 0 (cons 0 0 (cons 0 92130909279976 nil)))) <|
  .cons 6 12 (cons 10228766333621 0 (cons 0 0 (cons 31224735570665 0 (cons 0 0 (cons 0 1994970130254 nil))))) <|
  .cons 6 13 (cons 0 0 (cons 0 22746942040845 (cons 0 0 (cons 27402461198872 0 nil)))) <|
  .cons 6 14 (cons 101536048663044 0 (cons 0 0 (cons 94505421157753 0 (cons 0 0 (cons 0 190166373663159 nil))))) <|
  .cons 6 15 (cons 0 0 (cons 224668802825968 0 (cons 0 0 (cons 0 23619560739958 nil)))) <|
  .cons 6 16 (cons 0 0 (cons 639093083039798 0 (cons 0 0 (cons 131908435347593 0 nil)))) <|
  .cons 6 17 (cons 0 38738844552513 (cons 0 0 (cons 0 537211867077574 (cons 0 0 (cons 655920673032860 0 nil))))) <|
  .cons 7 7 (cons 0 0 (cons 137319318180899 0 (cons 0 0 (cons 0 26707421817932 nil)))) <|
  .cons 7 8 (cons 0 397494676900959 (cons 0 0 (cons 0 1645928425934300 (cons 0 0 (cons 757514501035811 0 nil))))) <|
  .cons 7 9 (cons 0 0 (cons 0 606229569497163 (cons 0 0 (cons 648315230019838 0 nil)))) <|
  .cons 7 10 (cons 0 0 (cons 0 66408401048469 (cons 0 0 (cons 92130909279976 0 nil)))) <|
  .cons 7 11 (cons 205342973924300 0 (cons 0 0 (cons 2796579218526487 0 (cons 0 0 (cons 0 1047966433386392 nil))))) <|
  .cons 7 12 (cons 0 0 (cons 22746942040845 0 (cons 0 0 (cons 0 27402461198872 nil)))) <|
  .cons 7 13 (cons 10228766333621 0 (cons 0 0 (cons 31224735570665 0 (cons 0 0 (cons 0 1994970130254 nil))))) <|
  .cons 7 14 (cons 0 0 (cons 0 224668802825968 (cons 0 0 (cons 23619560739958 0 nil)))) <|
  .cons 7 15 (cons 101536048663044 0 (cons 0 0 (cons 94505421157753 0 (cons 0 0 (cons 0 190166373663159 nil))))) <|
  .cons 7 16 (cons 38738844552513 0 (cons 0 0 (cons 537211867077574 0 (cons 0 0 (cons 0 655920673032860 nil))))) <|
  .cons 7 17 (cons 0 0 (cons 639093083039798 0 (cons 0 0 (cons 131908435347593 0 nil)))) <|
  .cons 8 8 (cons 0 0 (cons 19645013923503500 0 (cons 0 0 (cons 0 10568684064756438 nil)))) <|
  .cons 8 10 (cons 0 7494404548898570 (cons 0 0 (cons 17677781657035806 0 (cons 0 0 (cons 0 7241487640077289 nil))))) <|
  .cons 8 11 (cons 0 0 (cons 0 9846570961981082 (cons 0 0 (cons 0 5020886949037367 nil)))) <|
  .cons 8 12 (cons 0 54107079945260 (cons 0 0 (cons 838601669178946 0 (cons 0 0 (cons 0 801239295779427 nil))))) <|
  .cons 8 13 (cons 0 0 (cons 149859076041194 0 (cons 0 0 (cons 0 449909394830076 nil)))) <|
  .cons 8 14 (cons 540273566819551 0 (cons 0 0 (cons 0 1463380133167774 (cons 0 0 (cons 3699983502577985 0 nil))))) <|
  .cons 8 15 (cons 0 0 (cons 3125374535727918 0 (cons 0 0 (cons 0 4548448038523056 nil)))) <|
  .cons 8 16 (cons 0 0 (cons 8161631894666090 0 (cons 0 0 (cons 0 12029622190634320 nil)))) <|
  .cons 8 17 (cons 1085526075789364 0 (cons 0 0 (cons 0 2602806251418588 (cons 0 0 (cons 0 6663906452169738 nil))))) <|
  .cons 9 9 (cons 0 0 (cons 19645013923503500 0 (cons 0 0 (cons 0 10568684064756438 nil)))) <|
  .cons 9 10 (cons 0 0 (cons 9846570961981082 0 (cons 0 0 (cons 5020886949037367 0 nil)))) <|
  .cons 9 11 (cons 0 7494404548898570 (cons 0 0 (cons 17677781657035806 0 (cons 0 0 (cons 0 7241487640077289 nil))))) <|
  .cons 9 12 (cons 0 0 (cons 0 149859076041194 (cons 0 0 (cons 449909394830076 0 nil)))) <|
  .cons 9 13 (cons 0 54107079945260 (cons 0 0 (cons 838601669178946 0 (cons 0 0 (cons 0 801239295779427 nil))))) <|
  .cons 9 14 (cons 0 0 (cons 0 3125374535727918 (cons 0 0 (cons 4548448038523056 0 nil)))) <|
  .cons 9 15 (cons 540273566819551 0 (cons 0 0 (cons 0 1463380133167774 (cons 0 0 (cons 3699983502577985 0 nil))))) <|
  .cons 9 16 (cons 0 1085526075789364 (cons 0 0 (cons 2602806251418588 0 (cons 0 0 (cons 6663906452169738 0 nil))))) <|
  .cons 9 17 (cons 0 0 (cons 8161631894666090 0 (cons 0 0 (cons 0 12029622190634320 nil)))) <|
  .cons 10 10 (cons 0 0 (cons 19099525658484452 0 (cons 0 0 (cons 0 2071076277992208 nil)))) <|
  .cons 10 12 (cons 0 0 (cons 423807325481330 0 (cons 0 0 (cons 0 91411994832016 nil)))) <|
  .cons 10 13 (cons 0 350705213640235 (cons 0 0 (cons 105048646790711 0 (cons 0 0 (cons 338892674182004 0 nil))))) <|
  .cons 10 14 (cons 0 0 (cons 6268211035926965 0 (cons 0 0 (cons 0 7488583510153958 nil)))) <|
  .cons 10 15 (cons 0 1880371633726591 (cons 0 0 (cons 8707130884842877 0 (cons 0 0 (cons 0 5426877141683171 nil))))) <|
  .cons 10 16 (cons 0 3482838935450732 (cons 0 0 (cons 26147330770909288 0 (cons 0 0 (cons 0 16293421894311058 nil))))) <|
  .cons 10 17 (cons 0 0 (cons 0 14403282029552042 (cons 0 0 (cons 18335967682477980 0 nil)))) <|
  .cons 11 11 (cons 0 0 (cons 19099525658484452 0 (cons 0 0 (cons 0 2071076277992208 nil)))) <|
  .cons 11 12 (cons 350705213640235 0 (cons 0 0 (cons 0 105048646790711 (cons 0 0 (cons 0 338892674182004 nil))))) <|
  .cons 11 13 (cons 0 0 (cons 423807325481330 0 (cons 0 0 (cons 0 91411994832016 nil)))) <|
  .cons 11 14 (cons 1880371633726591 0 (cons 0 0 (cons 0 8707130884842877 (cons 0 0 (cons 5426877141683171 0 nil))))) <|
  .cons 11 15 (cons 0 0 (cons 6268211035926965 0 (cons 0 0 (cons 0 7488583510153958 nil)))) <|
  .cons 11 16 (cons 0 0 (cons 14403282029552042 0 (cons 0 0 (cons 0 18335967682477980 nil)))) <|
  .cons 11 17 (cons 0 3482838935450732 (cons 0 0 (cons 26147330770909288 0 (cons 0 0 (cons 0 16293421894311058 nil))))) <|
  .cons 12 12 (cons 0 0 (cons 55387483111439 0 (cons 0 0 (cons 0 32178714072232 nil)))) <|
  .cons 12 14 (cons 0 0 (cons 0 251577782019813 (cons 0 0 (cons 250422287338452 0 nil)))) <|
  .cons 12 15 (cons 140691523125669 0 (cons 0 0 (cons 843223321902309 0 (cons 0 0 (cons 0 699629096801196 nil))))) <|
  .cons 12 16 (cons 450068568511586 0 (cons 0 0 (cons 1755668717621329 0 (cons 0 0 (cons 0 1367095899717354 nil))))) <|
  .cons 12 17 (cons 0 0 (cons 0 307646208917902 (cons 0 0 (cons 310887802578027 0 nil)))) <|
  .cons 13 13 (cons 0 0 (cons 55387483111439 0 (cons 0 0 (cons 0 32178714072232 nil)))) <|
  .cons 13 14 (cons 0 140691523125669 (cons 0 0 (cons 0 843223321902309 (cons 0 0 (cons 699629096801196 0 nil))))) <|
  .cons 13 15 (cons 0 0 (cons 0 251577782019813 (cons 0 0 (cons 250422287338452 0 nil)))) <|
  .cons 13 16 (cons 0 0 (cons 307646208917902 0 (cons 0 0 (cons 0 310887802578027 nil)))) <|
  .cons 13 17 (cons 450068568511586 0 (cons 0 0 (cons 1755668717621329 0 (cons 0 0 (cons 0 1367095899717354 nil))))) <|
  .cons 14 14 (cons 0 0 (cons 9285487633828496 0 (cons 0 0 (cons 0 2114670763303891 nil)))) <|
  .cons 14 16 (cons 3956814553702870 0 (cons 0 0 (cons 0 14502106680093340 (cons 0 0 (cons 10821744828480994 0 nil))))) <|
  .cons 14 17 (cons 0 0 (cons 0 24170173285369424 (cons 0 0 (cons 18592909297780836 0 nil)))) <|
  .cons 15 15 (cons 0 0 (cons 9285487633828496 0 (cons 0 0 (cons 0 2114670763303891 nil)))) <|
  .cons 15 16 (cons 0 0 (cons 24170173285369424 0 (cons 0 0 (cons 0 18592909297780836 nil)))) <|
  .cons 15 17 (cons 3956814553702870 0 (cons 0 0 (cons 0 14502106680093340 (cons 0 0 (cons 10821744828480994 0 nil))))) <|
  .cons 16 16 (cons 0 0 (cons 32499719104267760 0 (cons 0 0 (cons 0 18115529889943308 nil)))) <|
  .cons 17 17 (cons 0 0 (cons 32499719104267760 0 (cons 0 0 (cons 0 18115529889943308 nil)))) <|
  .nil

theorem checkB10 : check18 64 15 19448100000000000 1 24 0 35 70 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
    [true, false, true, false, false, true, false, true, false, true, true, false, true, false, true, false, false, true]
    ⟨(cons 7193313337500 0 (cons 0 0 (cons 0 28773253350000 (cons 0 0 (cons 43159880025000 0 (cons 0 0 (cons 0 28773253350000 (cons 0 0 (cons 7193313337500 0 nil))))))))), (cons 6347451181837500 0 (cons 0 0 (cons 0 12694902363675000 (cons 0 0 (cons 6347451181837500 0 nil))))), (cons 3172251181837500 0 (cons 0 0 (cons 0 6344502363675000 (cons 0 0 (cons 3172251181837500 0 nil))))), nil, (cons 2808398250000000 0 (cons 0 0 (cons 0 8425194750000000 (cons 0 0 (cons 8425194750000000 0 (cons 0 0 (cons 0 2808398250000000 nil)))))))⟩
    ⟨(cons 45011626675000 0 (cons 0 0 (cons 0 180046506700000 (cons 0 0 (cons 270069760050000 0 (cons 0 0 (cons 0 180046506700000 (cons 0 0 (cons 45011626675000 0 nil))))))))), (cons 26200527363675000 0 (cons 0 0 (cons 0 52401054727350000 (cons 0 0 (cons 26200527363675000 0 nil))))), (cons 33355752363675000 0 (cons 0 0 (cons 0 66711504727350000 (cons 0 0 (cons 33355752363675000 0 nil))))), (cons 18522000000000000 0 (cons 0 0 (cons 0 37044000000000000 (cons 0 0 (cons 18522000000000000 0 nil))))), (cons 5616796500000000 0 (cons 0 0 (cons 0 16850389500000000 (cons 0 0 (cons 16850389500000000 0 (cons 0 0 (cons 0 5616796500000000 nil)))))))⟩
    ⟨(cons 119067195346840 0 (cons 0 0 (cons 0 556422473441110 (cons 0 0 (cons 1124148845859810 0 (cons 0 0 (cons 0 1336630074661570 (cons 0 0 (cons 1066129471730980 0 (cons 0 0 (cons 0 574170426488610 (cons 0 0 (cons 180792980350290 0 (cons 0 0 (cons 0 22915518696630 nil))))))))))))))), (cons 66717402363675000 0 (cons 0 0 (cons 0 133434804727350000 (cons 0 0 (cons 66717402363675000 0 nil))))), (cons 106531133147956440 0 (cons 0 0 (cons 0 248410044491616630 (cons 0 0 (cons 216533418892986510 0 (cons 0 0 (cons 0 124066980648162720 (cons 0 0 (cons 59518216844050230 0 (cons 0 0 (cons 0 10105743745213830 nil))))))))))), (cons 37044000000000000 0 (cons 0 0 (cons 0 74088000000000000 (cons 0 0 (cons 37044000000000000 0 nil))))), (cons 5616796500000000 0 (cons 0 0 (cons 0 16850389500000000 (cons 0 0 (cons 16850389500000000 0 (cons 0 0 (cons 0 5616796500000000 nil)))))))⟩
    (cons 0 0 (cons 0 151667659827180 (cons 0 0 (cons 812269078041960 0 (cons 0 0 (cons 0 1794160242931140 (cons 0 0 (cons 2095133137977600 0 (cons 0 0 (cons 0 1375943589486900 (cons 0 0 (cons 499619055647880 0 (cons 0 0 (cons 0 93079529551260 (cons 0 0 (cons 7829750129040 0 nil)))))))))))))))) (cons 0 0 (cons 0 66885437983786380 (cons 0 0 (cons 224439787448931600 0 (cons 0 0 (cons 0 275459654250983160 (cons 0 0 (cons 148594617897223680 0 (cons 0 0 (cons 0 34142232918292380 (cons 0 0 (cons 3452919806906640 0 nil)))))))))))) (cons 0 364900104936234 (cons 0 0 (cons 3653418783379113 0 (cons 0 0 (cons 0 9816819215667660 (cons 0 0 (cons 11344103100428931 0 (cons 0 0 (cons 0 6174952688621178 (cons 0 0 (cons 1490052072940767 0 (cons 0 0 (cons 0 113774369116464 (cons 0 0 (cons 0 17127578407275 nil)))))))))))))))
    certB10 = true := by decide +kernel

theorem triple : ∀ u₀ v₀ o₀ u₁ v₁ o₁ u₂ v₂ o₂, IsMode (8 / 7) 0 u₀ v₀ o₀ → IsMode (8 / 7) (5 / 3) u₁ v₁ o₁ → IsMode (8 / 7) (2 * (5 / 3)) u₂ v₂ o₂ →
    0 ≤ ∫ y in (-1 : ℝ)..1, (dens (50 / 1213) (1 / 20000) (fun _ => 1) (fun _ => 0) (8 / 7) 0 u₀ v₀ o₀ y / 2 + dens (50 / 1213) (1 / 20000) (fun _ => 1) (fun _ => 0) (8 / 7) (5 / 3) u₁ v₁ o₁ y +
      dens (50 / 1213) (1 / 20000) (fun _ => 1) (fun y => 6309 / 50000 * Roll.σ y) (8 / 7) (2 * (5 / 3)) u₂ v₂ o₂ y - link (fun y => 6309 / 50000 * Roll.R₁ y) (fun y => 6309 / 50000 * Roll.B y) v₀ o₀ v₁ o₁ y -
      link (fun y => 6309 / 50000 * Roll.R₁ y) (fun y => 6309 / 50000 * Roll.B y) v₁ o₁ v₂ o₂ y) := by
  intro u₀ v₀ o₀ u₁ v₁ o₁ u₂ v₂ o₂ h₀ h₁ h₂
  exact three_modes_nonneg h₀ h₁ h₂ (d := 21) (by norm_num) checkB10 (N := 117952726500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring⟩
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring⟩
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring⟩
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R₁, Roll.B]; push_cast; ring⟩

end ShearStability.Cert.BoxA
