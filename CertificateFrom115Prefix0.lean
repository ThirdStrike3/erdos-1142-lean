import CertificateFrom115Data
namespace Sieve
open Sieve.CertificateData115
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard4 : cover leaf 165723125265851 splits4 82861562696843 254926 := by decide +kernel
private theorem shard5 : cover leaf 165723125265851 splits4 82861562660425 254926 := by decide +kernel
private theorem shard6 : cover leaf 165723125265851 splits4 82861562806097 254926 := by decide +kernel
private theorem shard7 : cover leaf 165723125265851 splits4 82861562878933 254926 := by decide +kernel
private theorem shard3 : cover leaf 165723125265851 splits3 82861562660425 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562696843 254926 && (cover leaf 165723125265851 splits4 82861562660425 254926 && (cover leaf 165723125265851 splits4 82861562806097 254926 && (cover leaf 165723125265851 splits4 82861562878933 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard4, shard5, shard6, shard7⟩
private theorem shard9 : cover leaf 165723125265851 splits4 82861562885745 254926 := by decide +kernel
private theorem shard10 : cover leaf 165723125265851 splits4 82861562849327 254926 := by decide +kernel
private theorem shard11 : cover leaf 165723125265851 splits4 82861562740073 254926 := by decide +kernel
private theorem shard12 : cover leaf 165723125265851 splits4 82861562812909 254926 := by decide +kernel
private theorem shard8 : cover leaf 165723125265851 splits3 82861562667237 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562885745 254926 && (cover leaf 165723125265851 splits4 82861562849327 254926 && (cover leaf 165723125265851 splits4 82861562740073 254926 && (cover leaf 165723125265851 splits4 82861562812909 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard9, shard10, shard11, shard12⟩
private theorem shard14 : cover leaf 165723125265851 splits4 82861562819721 254926 := by decide +kernel
private theorem shard15 : cover leaf 165723125265851 splits4 82861562783303 254926 := by decide +kernel
private theorem shard16 : cover leaf 165723125265851 splits4 82861562674049 254926 := by decide +kernel
private theorem shard17 : cover leaf 165723125265851 splits4 82861562746885 254926 := by decide +kernel
private theorem shard13 : cover leaf 165723125265851 splits3 82861562637631 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562819721 254926 && (cover leaf 165723125265851 splits4 82861562783303 254926 && (cover leaf 165723125265851 splits4 82861562674049 254926 && (cover leaf 165723125265851 splits4 82861562746885 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard14, shard15, shard16, shard17⟩
private theorem shard19 : cover leaf 165723125265851 splits4 82861562687673 254926 := by decide +kernel
private theorem shard20 : cover leaf 165723125265851 splits4 82861562651255 254926 := by decide +kernel
private theorem shard21 : cover leaf 165723125265851 splits4 82861562796927 254926 := by decide +kernel
private theorem shard22 : cover leaf 165723125265851 splits4 82861562869763 254926 := by decide +kernel
private theorem shard18 : cover leaf 165723125265851 splits3 82861562651255 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562687673 254926 && (cover leaf 165723125265851 splits4 82861562651255 254926 && (cover leaf 165723125265851 splits4 82861562796927 254926 && (cover leaf 165723125265851 splits4 82861562869763 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard19, shard20, shard21, shard22⟩
private theorem shard24 : cover leaf 165723125265851 splits4 82861562678503 254926 := by decide +kernel
private theorem shard25 : cover leaf 165723125265851 splits4 82861562642085 254926 := by decide +kernel
private theorem shard26 : cover leaf 165723125265851 splits4 82861562787757 254926 := by decide +kernel
private theorem shard27 : cover leaf 165723125265851 splits4 82861562860593 254926 := by decide +kernel
private theorem shard23 : cover leaf 165723125265851 splits3 82861562642085 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562678503 254926 && (cover leaf 165723125265851 splits4 82861562642085 254926 && (cover leaf 165723125265851 splits4 82861562787757 254926 && (cover leaf 165723125265851 splits4 82861562860593 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard24, shard25, shard26, shard27⟩
private theorem shard29 : cover leaf 165723125265851 splits4 82861562660163 254926 := by decide +kernel
private theorem shard30 : cover leaf 165723125265851 splits4 82861562878671 254926 := by decide +kernel
private theorem shard31 : cover leaf 165723125265851 splits4 82861562769417 254926 := by decide +kernel
private theorem shard32 : cover leaf 165723125265851 splits4 82861562842253 254926 := by decide +kernel
private theorem shard28 : cover leaf 165723125265851 splits3 82861562660163 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562660163 254926 && (cover leaf 165723125265851 splits4 82861562878671 254926 && (cover leaf 165723125265851 splits4 82861562769417 254926 && (cover leaf 165723125265851 splits4 82861562842253 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard29, shard30, shard31, shard32⟩
private theorem shard34 : cover leaf 165723125265851 splits4 82861562878409 254926 := by decide +kernel
private theorem shard35 : cover leaf 165723125265851 splits4 82861562841991 254926 := by decide +kernel
private theorem shard36 : cover leaf 165723125265851 splits4 82861562732737 254926 := by decide +kernel
private theorem shard37 : cover leaf 165723125265851 splits4 82861562805573 254926 := by decide +kernel
private theorem shard33 : cover leaf 165723125265851 splits3 82861562659901 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562878409 254926 && (cover leaf 165723125265851 splits4 82861562841991 254926 && (cover leaf 165723125265851 splits4 82861562732737 254926 && (cover leaf 165723125265851 splits4 82861562805573 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard34, shard35, shard36, shard37⟩
private theorem shard39 : cover leaf 165723125265851 splits4 82861562680337 254926 := by decide +kernel
private theorem shard40 : cover leaf 165723125265851 splits4 82861562643919 254926 := by decide +kernel
private theorem shard41 : cover leaf 165723125265851 splits4 82861562789591 254926 := by decide +kernel
private theorem shard42 : cover leaf 165723125265851 splits4 82861562862427 254926 := by decide +kernel
private theorem shard38 : cover leaf 165723125265851 splits3 82861562643919 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562680337 254926 && (cover leaf 165723125265851 splits4 82861562643919 254926 && (cover leaf 165723125265851 splits4 82861562789591 254926 && (cover leaf 165723125265851 splits4 82861562862427 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard39, shard40, shard41, shard42⟩
private theorem shard44 : cover leaf 165723125265851 splits4 82861562643657 254926 := by decide +kernel
private theorem shard45 : cover leaf 165723125265851 splits4 82861562862165 254926 := by decide +kernel
private theorem shard46 : cover leaf 165723125265851 splits4 82861562752911 254926 := by decide +kernel
private theorem shard47 : cover leaf 165723125265851 splits4 82861562825747 254926 := by decide +kernel
private theorem shard43 : cover leaf 165723125265851 splits3 82861562643657 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562643657 254926 && (cover leaf 165723125265851 splits4 82861562862165 254926 && (cover leaf 165723125265851 splits4 82861562752911 254926 && (cover leaf 165723125265851 splits4 82861562825747 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard44, shard45, shard46, shard47⟩
private theorem shard49 : cover leaf 165723125265851 splits4 82861562871073 254926 := by decide +kernel
private theorem shard50 : cover leaf 165723125265851 splits4 82861562834655 254926 := by decide +kernel
private theorem shard51 : cover leaf 165723125265851 splits4 82861562725401 254926 := by decide +kernel
private theorem shard52 : cover leaf 165723125265851 splits4 82861562798237 254926 := by decide +kernel
private theorem shard48 : cover leaf 165723125265851 splits3 82861562652565 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562871073 254926 && (cover leaf 165723125265851 splits4 82861562834655 254926 && (cover leaf 165723125265851 splits4 82861562725401 254926 && (cover leaf 165723125265851 splits4 82861562798237 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard49, shard50, shard51, shard52⟩
private theorem shard54 : cover leaf 165723125265851 splits4 82861562805049 254926 := by decide +kernel
private theorem shard55 : cover leaf 165723125265851 splits4 82861562768631 254926 := by decide +kernel
private theorem shard56 : cover leaf 165723125265851 splits4 82861562659377 254926 := by decide +kernel
private theorem shard57 : cover leaf 165723125265851 splits4 82861562732213 254926 := by decide +kernel
private theorem shard53 : cover leaf 165723125265851 splits3 82861562659377 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562805049 254926 && (cover leaf 165723125265851 splits4 82861562768631 254926 && (cover leaf 165723125265851 splits4 82861562659377 254926 && (cover leaf 165723125265851 splits4 82861562732213 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard54, shard55, shard56, shard57⟩
private theorem shard59 : cover leaf 165723125265851 splits4 82861562739025 254926 := by decide +kernel
private theorem shard60 : cover leaf 165723125265851 splits4 82861562702607 254926 := by decide +kernel
private theorem shard61 : cover leaf 165723125265851 splits4 82861562848279 254926 := by decide +kernel
private theorem shard62 : cover leaf 165723125265851 splits4 82861562666189 254926 := by decide +kernel
private theorem shard58 : cover leaf 165723125265851 splits3 82861562666189 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562739025 254926 && (cover leaf 165723125265851 splits4 82861562702607 254926 && (cover leaf 165723125265851 splits4 82861562848279 254926 && (cover leaf 165723125265851 splits4 82861562666189 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard59, shard60, shard61, shard62⟩
private theorem shard64 : cover leaf 165723125265851 splits4 82861562861903 254926 := by decide +kernel
private theorem shard65 : cover leaf 165723125265851 splits4 82861562825485 254926 := by decide +kernel
private theorem shard66 : cover leaf 165723125265851 splits4 82861562716231 254926 := by decide +kernel
private theorem shard67 : cover leaf 165723125265851 splits4 82861562789067 254926 := by decide +kernel
private theorem shard63 : cover leaf 165723125265851 splits3 82861562643395 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562861903 254926 && (cover leaf 165723125265851 splits4 82861562825485 254926 && (cover leaf 165723125265851 splits4 82861562716231 254926 && (cover leaf 165723125265851 splits4 82861562789067 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard64, shard65, shard66, shard67⟩
private theorem shard69 : cover leaf 165723125265851 splits4 82861562663831 254926 := by decide +kernel
private theorem shard70 : cover leaf 165723125265851 splits4 82861562882339 254926 := by decide +kernel
private theorem shard71 : cover leaf 165723125265851 splits4 82861562773085 254926 := by decide +kernel
private theorem shard72 : cover leaf 165723125265851 splits4 82861562845921 254926 := by decide +kernel
private theorem shard68 : cover leaf 165723125265851 splits3 82861562663831 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562663831 254926 && (cover leaf 165723125265851 splits4 82861562882339 254926 && (cover leaf 165723125265851 splits4 82861562773085 254926 && (cover leaf 165723125265851 splits4 82861562845921 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard69, shard70, shard71, shard72⟩
private theorem shard74 : cover leaf 165723125265851 splits4 82861562816053 254926 := by decide +kernel
private theorem shard75 : cover leaf 165723125265851 splits4 82861562779635 254926 := by decide +kernel
private theorem shard76 : cover leaf 165723125265851 splits4 82861562670381 254926 := by decide +kernel
private theorem shard77 : cover leaf 165723125265851 splits4 82861562743217 254926 := by decide +kernel
private theorem shard73 : cover leaf 165723125265851 splits3 82861562633963 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562816053 254926 && (cover leaf 165723125265851 splits4 82861562779635 254926 && (cover leaf 165723125265851 splits4 82861562670381 254926 && (cover leaf 165723125265851 splits4 82861562743217 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard74, shard75, shard76, shard77⟩
private theorem shard79 : cover leaf 165723125265851 splits4 82861562797713 254926 := by decide +kernel
private theorem shard80 : cover leaf 165723125265851 splits4 82861562761295 254926 := by decide +kernel
private theorem shard81 : cover leaf 165723125265851 splits4 82861562652041 254926 := by decide +kernel
private theorem shard82 : cover leaf 165723125265851 splits4 82861562724877 254926 := by decide +kernel
private theorem shard78 : cover leaf 165723125265851 splits3 82861562652041 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562797713 254926 && (cover leaf 165723125265851 splits4 82861562761295 254926 && (cover leaf 165723125265851 splits4 82861562652041 254926 && (cover leaf 165723125265851 splits4 82861562724877 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard79, shard80, shard81, shard82⟩
private theorem shard84 : cover leaf 165723125265851 splits4 82861562845397 254926 := by decide +kernel
private theorem shard85 : cover leaf 165723125265851 splits4 82861562808979 254926 := by decide +kernel
private theorem shard86 : cover leaf 165723125265851 splits4 82861562699725 254926 := by decide +kernel
private theorem shard87 : cover leaf 165723125265851 splits4 82861562772561 254926 := by decide +kernel
private theorem shard83 : cover leaf 165723125265851 splits3 82861562663307 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562845397 254926 && (cover leaf 165723125265851 splits4 82861562808979 254926 && (cover leaf 165723125265851 splits4 82861562699725 254926 && (cover leaf 165723125265851 splits4 82861562772561 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard84, shard85, shard86, shard87⟩
private theorem shard89 : cover leaf 165723125265851 splits4 82861562779373 254926 := by decide +kernel
private theorem shard90 : cover leaf 165723125265851 splits4 82861562742955 254926 := by decide +kernel
private theorem shard91 : cover leaf 165723125265851 splits4 82861562633701 254926 := by decide +kernel
private theorem shard92 : cover leaf 165723125265851 splits4 82861562706537 254926 := by decide +kernel
private theorem shard88 : cover leaf 165723125265851 splits3 82861562633701 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562779373 254926 && (cover leaf 165723125265851 splits4 82861562742955 254926 && (cover leaf 165723125265851 splits4 82861562633701 254926 && (cover leaf 165723125265851 splits4 82861562706537 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard89, shard90, shard91, shard92⟩
private theorem shard94 : cover leaf 165723125265851 splits4 82861562883911 254926 := by decide +kernel
private theorem shard95 : cover leaf 165723125265851 splits4 82861562847493 254926 := by decide +kernel
private theorem shard96 : cover leaf 165723125265851 splits4 82861562738239 254926 := by decide +kernel
private theorem shard97 : cover leaf 165723125265851 splits4 82861562811075 254926 := by decide +kernel
private theorem shard93 : cover leaf 165723125265851 splits3 82861562665403 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562883911 254926 && (cover leaf 165723125265851 splits4 82861562847493 254926 && (cover leaf 165723125265851 splits4 82861562738239 254926 && (cover leaf 165723125265851 splits4 82861562811075 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard94, shard95, shard96, shard97⟩
private theorem shard99 : cover leaf 165723125265851 splits4 82861562874741 254926 := by decide +kernel
private theorem shard100 : cover leaf 165723125265851 splits4 82861562838323 254926 := by decide +kernel
private theorem shard101 : cover leaf 165723125265851 splits4 82861562729069 254926 := by decide +kernel
private theorem shard102 : cover leaf 165723125265851 splits4 82861562801905 254926 := by decide +kernel
private theorem shard98 : cover leaf 165723125265851 splits3 82861562656233 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562874741 254926 && (cover leaf 165723125265851 splits4 82861562838323 254926 && (cover leaf 165723125265851 splits4 82861562729069 254926 && (cover leaf 165723125265851 splits4 82861562801905 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard99, shard100, shard101, shard102⟩
private theorem shard104 : cover leaf 165723125265851 splits4 82861562865571 254926 := by decide +kernel
private theorem shard105 : cover leaf 165723125265851 splits4 82861562829153 254926 := by decide +kernel
private theorem shard106 : cover leaf 165723125265851 splits4 82861562719899 254926 := by decide +kernel
private theorem shard107 : cover leaf 165723125265851 splits4 82861562792735 254926 := by decide +kernel
private theorem shard103 : cover leaf 165723125265851 splits3 82861562647063 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562865571 254926 && (cover leaf 165723125265851 splits4 82861562829153 254926 && (cover leaf 165723125265851 splits4 82861562719899 254926 && (cover leaf 165723125265851 splits4 82861562792735 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard104, shard105, shard106, shard107⟩
private theorem shard109 : cover leaf 165723125265851 splits4 82861562790377 254926 := by decide +kernel
private theorem shard110 : cover leaf 165723125265851 splits4 82861562753959 254926 := by decide +kernel
private theorem shard111 : cover leaf 165723125265851 splits4 82861562644705 254926 := by decide +kernel
private theorem shard112 : cover leaf 165723125265851 splits4 82861562717541 254926 := by decide +kernel
private theorem shard108 : cover leaf 165723125265851 splits3 82861562644705 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562790377 254926 && (cover leaf 165723125265851 splits4 82861562753959 254926 && (cover leaf 165723125265851 splits4 82861562644705 254926 && (cover leaf 165723125265851 splits4 82861562717541 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard109, shard110, shard111, shard112⟩
private theorem shard114 : cover leaf 165723125265851 splits4 82861562658329 254926 := by decide +kernel
private theorem shard115 : cover leaf 165723125265851 splits4 82861562876837 254926 := by decide +kernel
private theorem shard116 : cover leaf 165723125265851 splits4 82861562767583 254926 := by decide +kernel
private theorem shard117 : cover leaf 165723125265851 splits4 82861562840419 254926 := by decide +kernel
private theorem shard113 : cover leaf 165723125265851 splits3 82861562658329 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562658329 254926 && (cover leaf 165723125265851 splits4 82861562876837 254926 && (cover leaf 165723125265851 splits4 82861562767583 254926 && (cover leaf 165723125265851 splits4 82861562840419 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard114, shard115, shard116, shard117⟩
private theorem shard119 : cover leaf 165723125265851 splits4 82861562781207 254926 := by decide +kernel
private theorem shard120 : cover leaf 165723125265851 splits4 82861562744789 254926 := by decide +kernel
private theorem shard121 : cover leaf 165723125265851 splits4 82861562635535 254926 := by decide +kernel
private theorem shard122 : cover leaf 165723125265851 splits4 82861562708371 254926 := by decide +kernel
private theorem shard118 : cover leaf 165723125265851 splits3 82861562635535 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562781207 254926 && (cover leaf 165723125265851 splits4 82861562744789 254926 && (cover leaf 165723125265851 splits4 82861562635535 254926 && (cover leaf 165723125265851 splits4 82861562708371 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard119, shard120, shard121, shard122⟩
theorem coverFrom115Prefix0 : cover leaf 165723125265851 splits2 82861562633177 262 := by
  apply cover_children
  change (cover leaf 165723125265851 splits3 82861562660425 36418 && (cover leaf 165723125265851 splits3 82861562667237 36418 && (cover leaf 165723125265851 splits3 82861562637631 36418 && (cover leaf 165723125265851 splits3 82861562651255 36418 && (cover leaf 165723125265851 splits3 82861562642085 36418 && (cover leaf 165723125265851 splits3 82861562660163 36418 && (cover leaf 165723125265851 splits3 82861562659901 36418 && (cover leaf 165723125265851 splits3 82861562643919 36418 && (cover leaf 165723125265851 splits3 82861562643657 36418 && (cover leaf 165723125265851 splits3 82861562652565 36418 && (cover leaf 165723125265851 splits3 82861562659377 36418 && (cover leaf 165723125265851 splits3 82861562666189 36418 && (cover leaf 165723125265851 splits3 82861562643395 36418 && (cover leaf 165723125265851 splits3 82861562663831 36418 && (cover leaf 165723125265851 splits3 82861562633963 36418 && (cover leaf 165723125265851 splits3 82861562652041 36418 && (cover leaf 165723125265851 splits3 82861562663307 36418 && (cover leaf 165723125265851 splits3 82861562633701 36418 && (cover leaf 165723125265851 splits3 82861562665403 36418 && (cover leaf 165723125265851 splits3 82861562656233 36418 && (cover leaf 165723125265851 splits3 82861562647063 36418 && (cover leaf 165723125265851 splits3 82861562644705 36418 && (cover leaf 165723125265851 splits3 82861562658329 36418 && (cover leaf 165723125265851 splits3 82861562635535 36418 && true)))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard3, shard8, shard13, shard18, shard23, shard28, shard33, shard38, shard43, shard48, shard53, shard58, shard63, shard68, shard73, shard78, shard83, shard88, shard93, shard98, shard103, shard108, shard113, shard118⟩
#print axioms coverFrom115Prefix0
end Sieve
