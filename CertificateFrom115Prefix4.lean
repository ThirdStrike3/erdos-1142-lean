import CertificateFrom115Data
namespace Sieve
open Sieve.CertificateData115
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard488 : cover leaf 165723125265851 splits4 82861562799981 254926 := by decide +kernel
private theorem shard489 : cover leaf 165723125265851 splits4 82861562763563 254926 := by decide +kernel
private theorem shard490 : cover leaf 165723125265851 splits4 82861562654309 254926 := by decide +kernel
private theorem shard491 : cover leaf 165723125265851 splits4 82861562727145 254926 := by decide +kernel
private theorem shard487 : cover leaf 165723125265851 splits3 82861562654309 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562799981 254926 && (cover leaf 165723125265851 splits4 82861562763563 254926 && (cover leaf 165723125265851 splits4 82861562654309 254926 && (cover leaf 165723125265851 splits4 82861562727145 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard488, shard489, shard490, shard491⟩
private theorem shard493 : cover leaf 165723125265851 splits4 82861562733957 254926 := by decide +kernel
private theorem shard494 : cover leaf 165723125265851 splits4 82861562697539 254926 := by decide +kernel
private theorem shard495 : cover leaf 165723125265851 splits4 82861562843211 254926 := by decide +kernel
private theorem shard496 : cover leaf 165723125265851 splits4 82861562661121 254926 := by decide +kernel
private theorem shard492 : cover leaf 165723125265851 splits3 82861562661121 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562733957 254926 && (cover leaf 165723125265851 splits4 82861562697539 254926 && (cover leaf 165723125265851 splits4 82861562843211 254926 && (cover leaf 165723125265851 splits4 82861562661121 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard493, shard494, shard495, shard496⟩
private theorem shard498 : cover leaf 165723125265851 splits4 82861562667933 254926 := by decide +kernel
private theorem shard499 : cover leaf 165723125265851 splits4 82861562886441 254926 := by decide +kernel
private theorem shard500 : cover leaf 165723125265851 splits4 82861562777187 254926 := by decide +kernel
private theorem shard501 : cover leaf 165723125265851 splits4 82861562850023 254926 := by decide +kernel
private theorem shard497 : cover leaf 165723125265851 splits3 82861562667933 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562667933 254926 && (cover leaf 165723125265851 splits4 82861562886441 254926 && (cover leaf 165723125265851 splits4 82861562777187 254926 && (cover leaf 165723125265851 splits4 82861562850023 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard498, shard499, shard500, shard501⟩
private theorem shard503 : cover leaf 165723125265851 splits4 82861562790811 254926 := by decide +kernel
private theorem shard504 : cover leaf 165723125265851 splits4 82861562754393 254926 := by decide +kernel
private theorem shard505 : cover leaf 165723125265851 splits4 82861562645139 254926 := by decide +kernel
private theorem shard506 : cover leaf 165723125265851 splits4 82861562717975 254926 := by decide +kernel
private theorem shard502 : cover leaf 165723125265851 splits3 82861562645139 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562790811 254926 && (cover leaf 165723125265851 splits4 82861562754393 254926 && (cover leaf 165723125265851 splits4 82861562645139 254926 && (cover leaf 165723125265851 splits4 82861562717975 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard503, shard504, shard505, shard506⟩
private theorem shard508 : cover leaf 165723125265851 splits4 82861562781641 254926 := by decide +kernel
private theorem shard509 : cover leaf 165723125265851 splits4 82861562745223 254926 := by decide +kernel
private theorem shard510 : cover leaf 165723125265851 splits4 82861562635969 254926 := by decide +kernel
private theorem shard511 : cover leaf 165723125265851 splits4 82861562708805 254926 := by decide +kernel
private theorem shard507 : cover leaf 165723125265851 splits3 82861562635969 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562781641 254926 && (cover leaf 165723125265851 splits4 82861562745223 254926 && (cover leaf 165723125265851 splits4 82861562635969 254926 && (cover leaf 165723125265851 splits4 82861562708805 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard508, shard509, shard510, shard511⟩
private theorem shard513 : cover leaf 165723125265851 splits4 82861562763301 254926 := by decide +kernel
private theorem shard514 : cover leaf 165723125265851 splits4 82861562726883 254926 := by decide +kernel
private theorem shard515 : cover leaf 165723125265851 splits4 82861562872555 254926 := by decide +kernel
private theorem shard516 : cover leaf 165723125265851 splits4 82861562690465 254926 := by decide +kernel
private theorem shard512 : cover leaf 165723125265851 splits3 82861562654047 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562763301 254926 && (cover leaf 165723125265851 splits4 82861562726883 254926 && (cover leaf 165723125265851 splits4 82861562872555 254926 && (cover leaf 165723125265851 splits4 82861562690465 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard513, shard514, shard515, shard516⟩
private theorem shard518 : cover leaf 165723125265851 splits4 82861562726621 254926 := by decide +kernel
private theorem shard519 : cover leaf 165723125265851 splits4 82861562690203 254926 := by decide +kernel
private theorem shard520 : cover leaf 165723125265851 splits4 82861562835875 254926 := by decide +kernel
private theorem shard521 : cover leaf 165723125265851 splits4 82861562653785 254926 := by decide +kernel
private theorem shard517 : cover leaf 165723125265851 splits3 82861562653785 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562726621 254926 && (cover leaf 165723125265851 splits4 82861562690203 254926 && (cover leaf 165723125265851 splits4 82861562835875 254926 && (cover leaf 165723125265851 splits4 82861562653785 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard518, shard519, shard520, shard521⟩
private theorem shard523 : cover leaf 165723125265851 splits4 82861562783475 254926 := by decide +kernel
private theorem shard524 : cover leaf 165723125265851 splits4 82861562747057 254926 := by decide +kernel
private theorem shard525 : cover leaf 165723125265851 splits4 82861562637803 254926 := by decide +kernel
private theorem shard526 : cover leaf 165723125265851 splits4 82861562710639 254926 := by decide +kernel
private theorem shard522 : cover leaf 165723125265851 splits3 82861562637803 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562783475 254926 && (cover leaf 165723125265851 splits4 82861562747057 254926 && (cover leaf 165723125265851 splits4 82861562637803 254926 && (cover leaf 165723125265851 splits4 82861562710639 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard523, shard524, shard525, shard526⟩
private theorem shard528 : cover leaf 165723125265851 splits4 82861562746795 254926 := by decide +kernel
private theorem shard529 : cover leaf 165723125265851 splits4 82861562710377 254926 := by decide +kernel
private theorem shard530 : cover leaf 165723125265851 splits4 82861562856049 254926 := by decide +kernel
private theorem shard531 : cover leaf 165723125265851 splits4 82861562673959 254926 := by decide +kernel
private theorem shard527 : cover leaf 165723125265851 splits3 82861562637541 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562746795 254926 && (cover leaf 165723125265851 splits4 82861562710377 254926 && (cover leaf 165723125265851 splits4 82861562856049 254926 && (cover leaf 165723125265851 splits4 82861562673959 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard528, shard529, shard530, shard531⟩
private theorem shard533 : cover leaf 165723125265851 splits4 82861562719285 254926 := by decide +kernel
private theorem shard534 : cover leaf 165723125265851 splits4 82861562682867 254926 := by decide +kernel
private theorem shard535 : cover leaf 165723125265851 splits4 82861562828539 254926 := by decide +kernel
private theorem shard536 : cover leaf 165723125265851 splits4 82861562646449 254926 := by decide +kernel
private theorem shard532 : cover leaf 165723125265851 splits3 82861562646449 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562719285 254926 && (cover leaf 165723125265851 splits4 82861562682867 254926 && (cover leaf 165723125265851 splits4 82861562828539 254926 && (cover leaf 165723125265851 splits4 82861562646449 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard533, shard534, shard535, shard536⟩
private theorem shard538 : cover leaf 165723125265851 splits4 82861562653261 254926 := by decide +kernel
private theorem shard539 : cover leaf 165723125265851 splits4 82861562871769 254926 := by decide +kernel
private theorem shard540 : cover leaf 165723125265851 splits4 82861562762515 254926 := by decide +kernel
private theorem shard541 : cover leaf 165723125265851 splits4 82861562835351 254926 := by decide +kernel
private theorem shard537 : cover leaf 165723125265851 splits3 82861562653261 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562653261 254926 && (cover leaf 165723125265851 splits4 82861562871769 254926 && (cover leaf 165723125265851 splits4 82861562762515 254926 && (cover leaf 165723125265851 splits4 82861562835351 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard538, shard539, shard540, shard541⟩
private theorem shard543 : cover leaf 165723125265851 splits4 82861562842163 254926 := by decide +kernel
private theorem shard544 : cover leaf 165723125265851 splits4 82861562805745 254926 := by decide +kernel
private theorem shard545 : cover leaf 165723125265851 splits4 82861562696491 254926 := by decide +kernel
private theorem shard546 : cover leaf 165723125265851 splits4 82861562769327 254926 := by decide +kernel
private theorem shard542 : cover leaf 165723125265851 splits3 82861562660073 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562842163 254926 && (cover leaf 165723125265851 splits4 82861562805745 254926 && (cover leaf 165723125265851 splits4 82861562696491 254926 && (cover leaf 165723125265851 splits4 82861562769327 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard543, shard544, shard545, shard546⟩
private theorem shard548 : cover leaf 165723125265851 splits4 82861562710115 254926 := by decide +kernel
private theorem shard549 : cover leaf 165723125265851 splits4 82861562673697 254926 := by decide +kernel
private theorem shard550 : cover leaf 165723125265851 splits4 82861562819369 254926 := by decide +kernel
private theorem shard551 : cover leaf 165723125265851 splits4 82861562637279 254926 := by decide +kernel
private theorem shard547 : cover leaf 165723125265851 splits3 82861562637279 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562710115 254926 && (cover leaf 165723125265851 splits4 82861562673697 254926 && (cover leaf 165723125265851 splits4 82861562819369 254926 && (cover leaf 165723125265851 splits4 82861562637279 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard548, shard549, shard550, shard551⟩
private theorem shard553 : cover leaf 165723125265851 splits4 82861562766969 254926 := by decide +kernel
private theorem shard554 : cover leaf 165723125265851 splits4 82861562730551 254926 := by decide +kernel
private theorem shard555 : cover leaf 165723125265851 splits4 82861562876223 254926 := by decide +kernel
private theorem shard556 : cover leaf 165723125265851 splits4 82861562694133 254926 := by decide +kernel
private theorem shard552 : cover leaf 165723125265851 splits3 82861562657715 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562766969 254926 && (cover leaf 165723125265851 splits4 82861562730551 254926 && (cover leaf 165723125265851 splits4 82861562876223 254926 && (cover leaf 165723125265851 splits4 82861562694133 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard553, shard554, shard555, shard556⟩
private theorem shard558 : cover leaf 165723125265851 splits4 82861562664265 254926 := by decide +kernel
private theorem shard559 : cover leaf 165723125265851 splits4 82861562882773 254926 := by decide +kernel
private theorem shard560 : cover leaf 165723125265851 splits4 82861562773519 254926 := by decide +kernel
private theorem shard561 : cover leaf 165723125265851 splits4 82861562846355 254926 := by decide +kernel
private theorem shard557 : cover leaf 165723125265851 splits3 82861562664265 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562664265 254926 && (cover leaf 165723125265851 splits4 82861562882773 254926 && (cover leaf 165723125265851 splits4 82861562773519 254926 && (cover leaf 165723125265851 splits4 82861562846355 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard558, shard559, shard560, shard561⟩
private theorem shard563 : cover leaf 165723125265851 splits4 82861562645925 254926 := by decide +kernel
private theorem shard564 : cover leaf 165723125265851 splits4 82861562864433 254926 := by decide +kernel
private theorem shard565 : cover leaf 165723125265851 splits4 82861562755179 254926 := by decide +kernel
private theorem shard566 : cover leaf 165723125265851 splits4 82861562828015 254926 := by decide +kernel
private theorem shard562 : cover leaf 165723125265851 splits3 82861562645925 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562645925 254926 && (cover leaf 165723125265851 splits4 82861562864433 254926 && (cover leaf 165723125265851 splits4 82861562755179 254926 && (cover leaf 165723125265851 splits4 82861562828015 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard563, shard564, shard565, shard566⟩
private theorem shard568 : cover leaf 165723125265851 splits4 82861562693609 254926 := by decide +kernel
private theorem shard569 : cover leaf 165723125265851 splits4 82861562657191 254926 := by decide +kernel
private theorem shard570 : cover leaf 165723125265851 splits4 82861562802863 254926 := by decide +kernel
private theorem shard571 : cover leaf 165723125265851 splits4 82861562875699 254926 := by decide +kernel
private theorem shard567 : cover leaf 165723125265851 splits3 82861562657191 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562693609 254926 && (cover leaf 165723125265851 splits4 82861562657191 254926 && (cover leaf 165723125265851 splits4 82861562802863 254926 && (cover leaf 165723125265851 splits4 82861562875699 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard568, shard569, shard570, shard571⟩
private theorem shard573 : cover leaf 165723125265851 splits4 82861562882511 254926 := by decide +kernel
private theorem shard574 : cover leaf 165723125265851 splits4 82861562846093 254926 := by decide +kernel
private theorem shard575 : cover leaf 165723125265851 splits4 82861562736839 254926 := by decide +kernel
private theorem shard576 : cover leaf 165723125265851 splits4 82861562809675 254926 := by decide +kernel
private theorem shard572 : cover leaf 165723125265851 splits3 82861562664003 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562882511 254926 && (cover leaf 165723125265851 splits4 82861562846093 254926 && (cover leaf 165723125265851 splits4 82861562736839 254926 && (cover leaf 165723125265851 splits4 82861562809675 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard573, shard574, shard575, shard576⟩
private theorem shard578 : cover leaf 165723125265851 splits4 82861562732123 254926 := by decide +kernel
private theorem shard579 : cover leaf 165723125265851 splits4 82861562695705 254926 := by decide +kernel
private theorem shard580 : cover leaf 165723125265851 splits4 82861562841377 254926 := by decide +kernel
private theorem shard581 : cover leaf 165723125265851 splits4 82861562659287 254926 := by decide +kernel
private theorem shard577 : cover leaf 165723125265851 splits3 82861562659287 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562732123 254926 && (cover leaf 165723125265851 splits4 82861562695705 254926 && (cover leaf 165723125265851 splits4 82861562841377 254926 && (cover leaf 165723125265851 splits4 82861562659287 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard578, shard579, shard580, shard581⟩
private theorem shard583 : cover leaf 165723125265851 splits4 82861562722953 254926 := by decide +kernel
private theorem shard584 : cover leaf 165723125265851 splits4 82861562686535 254926 := by decide +kernel
private theorem shard585 : cover leaf 165723125265851 splits4 82861562832207 254926 := by decide +kernel
private theorem shard586 : cover leaf 165723125265851 splits4 82861562650117 254926 := by decide +kernel
private theorem shard582 : cover leaf 165723125265851 splits3 82861562650117 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562722953 254926 && (cover leaf 165723125265851 splits4 82861562686535 254926 && (cover leaf 165723125265851 splits4 82861562832207 254926 && (cover leaf 165723125265851 splits4 82861562650117 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard583, shard584, shard585, shard586⟩
private theorem shard588 : cover leaf 165723125265851 splits4 82861562713783 254926 := by decide +kernel
private theorem shard589 : cover leaf 165723125265851 splits4 82861562677365 254926 := by decide +kernel
private theorem shard590 : cover leaf 165723125265851 splits4 82861562823037 254926 := by decide +kernel
private theorem shard591 : cover leaf 165723125265851 splits4 82861562640947 254926 := by decide +kernel
private theorem shard587 : cover leaf 165723125265851 splits3 82861562640947 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562713783 254926 && (cover leaf 165723125265851 splits4 82861562677365 254926 && (cover leaf 165723125265851 splits4 82861562823037 254926 && (cover leaf 165723125265851 splits4 82861562640947 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard588, shard589, shard590, shard591⟩
private theorem shard593 : cover leaf 165723125265851 splits4 82861562638589 254926 := by decide +kernel
private theorem shard594 : cover leaf 165723125265851 splits4 82861562857097 254926 := by decide +kernel
private theorem shard595 : cover leaf 165723125265851 splits4 82861562747843 254926 := by decide +kernel
private theorem shard596 : cover leaf 165723125265851 splits4 82861562820679 254926 := by decide +kernel
private theorem shard592 : cover leaf 165723125265851 splits3 82861562638589 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562638589 254926 && (cover leaf 165723125265851 splits4 82861562857097 254926 && (cover leaf 165723125265851 splits4 82861562747843 254926 && (cover leaf 165723125265851 splits4 82861562820679 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard593, shard594, shard595, shard596⟩
private theorem shard598 : cover leaf 165723125265851 splits4 82861562761467 254926 := by decide +kernel
private theorem shard599 : cover leaf 165723125265851 splits4 82861562725049 254926 := by decide +kernel
private theorem shard600 : cover leaf 165723125265851 splits4 82861562870721 254926 := by decide +kernel
private theorem shard601 : cover leaf 165723125265851 splits4 82861562688631 254926 := by decide +kernel
private theorem shard597 : cover leaf 165723125265851 splits3 82861562652213 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562761467 254926 && (cover leaf 165723125265851 splits4 82861562725049 254926 && (cover leaf 165723125265851 splits4 82861562870721 254926 && (cover leaf 165723125265851 splits4 82861562688631 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard598, shard599, shard600, shard601⟩
private theorem shard603 : cover leaf 165723125265851 splits4 82861562884345 254926 := by decide +kernel
private theorem shard604 : cover leaf 165723125265851 splits4 82861562847927 254926 := by decide +kernel
private theorem shard605 : cover leaf 165723125265851 splits4 82861562738673 254926 := by decide +kernel
private theorem shard606 : cover leaf 165723125265851 splits4 82861562811509 254926 := by decide +kernel
private theorem shard602 : cover leaf 165723125265851 splits3 82861562665837 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562884345 254926 && (cover leaf 165723125265851 splits4 82861562847927 254926 && (cover leaf 165723125265851 splits4 82861562738673 254926 && (cover leaf 165723125265851 splits4 82861562811509 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard603, shard604, shard605, shard606⟩
theorem coverFrom115Prefix4 : cover leaf 165723125265851 splits2 82861562633087 262 := by
  apply cover_children
  change (cover leaf 165723125265851 splits3 82861562654309 36418 && (cover leaf 165723125265851 splits3 82861562661121 36418 && (cover leaf 165723125265851 splits3 82861562667933 36418 && (cover leaf 165723125265851 splits3 82861562645139 36418 && (cover leaf 165723125265851 splits3 82861562635969 36418 && (cover leaf 165723125265851 splits3 82861562654047 36418 && (cover leaf 165723125265851 splits3 82861562653785 36418 && (cover leaf 165723125265851 splits3 82861562637803 36418 && (cover leaf 165723125265851 splits3 82861562637541 36418 && (cover leaf 165723125265851 splits3 82861562646449 36418 && (cover leaf 165723125265851 splits3 82861562653261 36418 && (cover leaf 165723125265851 splits3 82861562660073 36418 && (cover leaf 165723125265851 splits3 82861562637279 36418 && (cover leaf 165723125265851 splits3 82861562657715 36418 && (cover leaf 165723125265851 splits3 82861562664265 36418 && (cover leaf 165723125265851 splits3 82861562645925 36418 && (cover leaf 165723125265851 splits3 82861562657191 36418 && (cover leaf 165723125265851 splits3 82861562664003 36418 && (cover leaf 165723125265851 splits3 82861562659287 36418 && (cover leaf 165723125265851 splits3 82861562650117 36418 && (cover leaf 165723125265851 splits3 82861562640947 36418 && (cover leaf 165723125265851 splits3 82861562638589 36418 && (cover leaf 165723125265851 splits3 82861562652213 36418 && (cover leaf 165723125265851 splits3 82861562665837 36418 && true)))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard487, shard492, shard497, shard502, shard507, shard512, shard517, shard522, shard527, shard532, shard537, shard542, shard547, shard552, shard557, shard562, shard567, shard572, shard577, shard582, shard587, shard592, shard597, shard602⟩
#print axioms coverFrom115Prefix4
end Sieve
