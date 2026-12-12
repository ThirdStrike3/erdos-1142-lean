import CertificateFrom115Data
namespace Sieve
open Sieve.CertificateData115
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard367 : cover leaf 165723125265851 splits4 82861562854469 254926 := by decide +kernel
private theorem shard368 : cover leaf 165723125265851 splits4 82861562818051 254926 := by decide +kernel
private theorem shard369 : cover leaf 165723125265851 splits4 82861562708797 254926 := by decide +kernel
private theorem shard370 : cover leaf 165723125265851 splits4 82861562781633 254926 := by decide +kernel
private theorem shard366 : cover leaf 165723125265851 splits3 82861562635961 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562854469 254926 && (cover leaf 165723125265851 splits4 82861562818051 254926 && (cover leaf 165723125265851 splits4 82861562708797 254926 && (cover leaf 165723125265851 splits4 82861562781633 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard367, shard368, shard369, shard370⟩
private theorem shard372 : cover leaf 165723125265851 splits4 82861562788445 254926 := by decide +kernel
private theorem shard373 : cover leaf 165723125265851 splits4 82861562752027 254926 := by decide +kernel
private theorem shard374 : cover leaf 165723125265851 splits4 82861562642773 254926 := by decide +kernel
private theorem shard375 : cover leaf 165723125265851 splits4 82861562715609 254926 := by decide +kernel
private theorem shard371 : cover leaf 165723125265851 splits3 82861562642773 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562788445 254926 && (cover leaf 165723125265851 splits4 82861562752027 254926 && (cover leaf 165723125265851 splits4 82861562642773 254926 && (cover leaf 165723125265851 splits4 82861562715609 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard372, shard373, shard374, shard375⟩
private theorem shard377 : cover leaf 165723125265851 splits4 82861562722421 254926 := by decide +kernel
private theorem shard378 : cover leaf 165723125265851 splits4 82861562686003 254926 := by decide +kernel
private theorem shard379 : cover leaf 165723125265851 splits4 82861562831675 254926 := by decide +kernel
private theorem shard380 : cover leaf 165723125265851 splits4 82861562649585 254926 := by decide +kernel
private theorem shard376 : cover leaf 165723125265851 splits3 82861562649585 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562722421 254926 && (cover leaf 165723125265851 splits4 82861562686003 254926 && (cover leaf 165723125265851 splits4 82861562831675 254926 && (cover leaf 165723125265851 splits4 82861562649585 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard377, shard378, shard379, shard380⟩
private theorem shard382 : cover leaf 165723125265851 splits4 82861562845299 254926 := by decide +kernel
private theorem shard383 : cover leaf 165723125265851 splits4 82861562808881 254926 := by decide +kernel
private theorem shard384 : cover leaf 165723125265851 splits4 82861562699627 254926 := by decide +kernel
private theorem shard385 : cover leaf 165723125265851 splits4 82861562772463 254926 := by decide +kernel
private theorem shard381 : cover leaf 165723125265851 splits3 82861562663209 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562845299 254926 && (cover leaf 165723125265851 splits4 82861562808881 254926 && (cover leaf 165723125265851 splits4 82861562699627 254926 && (cover leaf 165723125265851 splits4 82861562772463 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard382, shard383, shard384, shard385⟩
private theorem shard387 : cover leaf 165723125265851 splits4 82861562836129 254926 := by decide +kernel
private theorem shard388 : cover leaf 165723125265851 splits4 82861562799711 254926 := by decide +kernel
private theorem shard389 : cover leaf 165723125265851 splits4 82861562690457 254926 := by decide +kernel
private theorem shard390 : cover leaf 165723125265851 splits4 82861562763293 254926 := by decide +kernel
private theorem shard386 : cover leaf 165723125265851 splits3 82861562654039 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562836129 254926 && (cover leaf 165723125265851 splits4 82861562799711 254926 && (cover leaf 165723125265851 splits4 82861562690457 254926 && (cover leaf 165723125265851 splits4 82861562763293 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard387, shard388, shard389, shard390⟩
private theorem shard392 : cover leaf 165723125265851 splits4 82861562817789 254926 := by decide +kernel
private theorem shard393 : cover leaf 165723125265851 splits4 82861562781371 254926 := by decide +kernel
private theorem shard394 : cover leaf 165723125265851 splits4 82861562672117 254926 := by decide +kernel
private theorem shard395 : cover leaf 165723125265851 splits4 82861562744953 254926 := by decide +kernel
private theorem shard391 : cover leaf 165723125265851 splits3 82861562635699 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562817789 254926 && (cover leaf 165723125265851 splits4 82861562781371 254926 && (cover leaf 165723125265851 splits4 82861562672117 254926 && (cover leaf 165723125265851 splits4 82861562744953 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard392, shard393, shard394, shard395⟩
private theorem shard397 : cover leaf 165723125265851 splits4 82861562781109 254926 := by decide +kernel
private theorem shard398 : cover leaf 165723125265851 splits4 82861562744691 254926 := by decide +kernel
private theorem shard399 : cover leaf 165723125265851 splits4 82861562635437 254926 := by decide +kernel
private theorem shard400 : cover leaf 165723125265851 splits4 82861562708273 254926 := by decide +kernel
private theorem shard396 : cover leaf 165723125265851 splits3 82861562635437 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562781109 254926 && (cover leaf 165723125265851 splits4 82861562744691 254926 && (cover leaf 165723125265851 splits4 82861562635437 254926 && (cover leaf 165723125265851 splits4 82861562708273 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard397, shard398, shard399, shard400⟩
private theorem shard402 : cover leaf 165723125265851 splits4 82861562837963 254926 := by decide +kernel
private theorem shard403 : cover leaf 165723125265851 splits4 82861562801545 254926 := by decide +kernel
private theorem shard404 : cover leaf 165723125265851 splits4 82861562692291 254926 := by decide +kernel
private theorem shard405 : cover leaf 165723125265851 splits4 82861562765127 254926 := by decide +kernel
private theorem shard401 : cover leaf 165723125265851 splits3 82861562655873 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562837963 254926 && (cover leaf 165723125265851 splits4 82861562801545 254926 && (cover leaf 165723125265851 splits4 82861562692291 254926 && (cover leaf 165723125265851 splits4 82861562765127 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard402, shard403, shard404, shard405⟩
private theorem shard407 : cover leaf 165723125265851 splits4 82861562801283 254926 := by decide +kernel
private theorem shard408 : cover leaf 165723125265851 splits4 82861562764865 254926 := by decide +kernel
private theorem shard409 : cover leaf 165723125265851 splits4 82861562655611 254926 := by decide +kernel
private theorem shard410 : cover leaf 165723125265851 splits4 82861562728447 254926 := by decide +kernel
private theorem shard406 : cover leaf 165723125265851 splits3 82861562655611 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562801283 254926 && (cover leaf 165723125265851 splits4 82861562764865 254926 && (cover leaf 165723125265851 splits4 82861562655611 254926 && (cover leaf 165723125265851 splits4 82861562728447 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard407, shard408, shard409, shard410⟩
private theorem shard412 : cover leaf 165723125265851 splits4 82861562773773 254926 := by decide +kernel
private theorem shard413 : cover leaf 165723125265851 splits4 82861562737355 254926 := by decide +kernel
private theorem shard414 : cover leaf 165723125265851 splits4 82861562883027 254926 := by decide +kernel
private theorem shard415 : cover leaf 165723125265851 splits4 82861562700937 254926 := by decide +kernel
private theorem shard411 : cover leaf 165723125265851 splits3 82861562664519 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562773773 254926 && (cover leaf 165723125265851 splits4 82861562737355 254926 && (cover leaf 165723125265851 splits4 82861562883027 254926 && (cover leaf 165723125265851 splits4 82861562700937 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard412, shard413, shard414, shard415⟩
private theorem shard417 : cover leaf 165723125265851 splits4 82861562707749 254926 := by decide +kernel
private theorem shard418 : cover leaf 165723125265851 splits4 82861562671331 254926 := by decide +kernel
private theorem shard419 : cover leaf 165723125265851 splits4 82861562817003 254926 := by decide +kernel
private theorem shard420 : cover leaf 165723125265851 splits4 82861562634913 254926 := by decide +kernel
private theorem shard416 : cover leaf 165723125265851 splits3 82861562634913 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562707749 254926 && (cover leaf 165723125265851 splits4 82861562671331 254926 && (cover leaf 165723125265851 splits4 82861562817003 254926 && (cover leaf 165723125265851 splits4 82861562634913 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard417, shard418, shard419, shard420⟩
private theorem shard422 : cover leaf 165723125265851 splits4 82861562641725 254926 := by decide +kernel
private theorem shard423 : cover leaf 165723125265851 splits4 82861562860233 254926 := by decide +kernel
private theorem shard424 : cover leaf 165723125265851 splits4 82861562750979 254926 := by decide +kernel
private theorem shard425 : cover leaf 165723125265851 splits4 82861562823815 254926 := by decide +kernel
private theorem shard421 : cover leaf 165723125265851 splits3 82861562641725 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562641725 254926 && (cover leaf 165723125265851 splits4 82861562860233 254926 && (cover leaf 165723125265851 splits4 82861562750979 254926 && (cover leaf 165723125265851 splits4 82861562823815 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard422, shard423, shard424, shard425⟩
private theorem shard427 : cover leaf 165723125265851 splits4 82861562764603 254926 := by decide +kernel
private theorem shard428 : cover leaf 165723125265851 splits4 82861562728185 254926 := by decide +kernel
private theorem shard429 : cover leaf 165723125265851 splits4 82861562873857 254926 := by decide +kernel
private theorem shard430 : cover leaf 165723125265851 splits4 82861562691767 254926 := by decide +kernel
private theorem shard426 : cover leaf 165723125265851 splits3 82861562655349 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562764603 254926 && (cover leaf 165723125265851 splits4 82861562728185 254926 && (cover leaf 165723125265851 splits4 82861562873857 254926 && (cover leaf 165723125265851 splits4 82861562691767 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard427, shard428, shard429, shard430⟩
private theorem shard432 : cover leaf 165723125265851 splits4 82861562821457 254926 := by decide +kernel
private theorem shard433 : cover leaf 165723125265851 splits4 82861562785039 254926 := by decide +kernel
private theorem shard434 : cover leaf 165723125265851 splits4 82861562675785 254926 := by decide +kernel
private theorem shard435 : cover leaf 165723125265851 splits4 82861562748621 254926 := by decide +kernel
private theorem shard431 : cover leaf 165723125265851 splits3 82861562639367 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562821457 254926 && (cover leaf 165723125265851 splits4 82861562785039 254926 && (cover leaf 165723125265851 splits4 82861562675785 254926 && (cover leaf 165723125265851 splits4 82861562748621 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard432, shard433, shard434, shard435⟩
private theorem shard437 : cover leaf 165723125265851 splits4 82861562718753 254926 := by decide +kernel
private theorem shard438 : cover leaf 165723125265851 splits4 82861562682335 254926 := by decide +kernel
private theorem shard439 : cover leaf 165723125265851 splits4 82861562828007 254926 := by decide +kernel
private theorem shard440 : cover leaf 165723125265851 splits4 82861562645917 254926 := by decide +kernel
private theorem shard436 : cover leaf 165723125265851 splits3 82861562645917 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562718753 254926 && (cover leaf 165723125265851 splits4 82861562682335 254926 && (cover leaf 165723125265851 splits4 82861562828007 254926 && (cover leaf 165723125265851 splits4 82861562645917 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard437, shard438, shard439, shard440⟩
private theorem shard442 : cover leaf 165723125265851 splits4 82861562700413 254926 := by decide +kernel
private theorem shard443 : cover leaf 165723125265851 splits4 82861562663995 254926 := by decide +kernel
private theorem shard444 : cover leaf 165723125265851 splits4 82861562809667 254926 := by decide +kernel
private theorem shard445 : cover leaf 165723125265851 splits4 82861562882503 254926 := by decide +kernel
private theorem shard441 : cover leaf 165723125265851 splits3 82861562663995 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562700413 254926 && (cover leaf 165723125265851 splits4 82861562663995 254926 && (cover leaf 165723125265851 splits4 82861562809667 254926 && (cover leaf 165723125265851 splits4 82861562882503 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard442, shard443, shard444, shard445⟩
private theorem shard447 : cover leaf 165723125265851 splits4 82861562748097 254926 := by decide +kernel
private theorem shard448 : cover leaf 165723125265851 splits4 82861562711679 254926 := by decide +kernel
private theorem shard449 : cover leaf 165723125265851 splits4 82861562857351 254926 := by decide +kernel
private theorem shard450 : cover leaf 165723125265851 splits4 82861562675261 254926 := by decide +kernel
private theorem shard446 : cover leaf 165723125265851 splits3 82861562638843 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562748097 254926 && (cover leaf 165723125265851 splits4 82861562711679 254926 && (cover leaf 165723125265851 splits4 82861562857351 254926 && (cover leaf 165723125265851 splits4 82861562675261 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard447, shard448, shard449, shard450⟩
private theorem shard452 : cover leaf 165723125265851 splits4 82861562682073 254926 := by decide +kernel
private theorem shard453 : cover leaf 165723125265851 splits4 82861562645655 254926 := by decide +kernel
private theorem shard454 : cover leaf 165723125265851 splits4 82861562791327 254926 := by decide +kernel
private theorem shard455 : cover leaf 165723125265851 splits4 82861562864163 254926 := by decide +kernel
private theorem shard451 : cover leaf 165723125265851 splits3 82861562645655 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562682073 254926 && (cover leaf 165723125265851 splits4 82861562645655 254926 && (cover leaf 165723125265851 splits4 82861562791327 254926 && (cover leaf 165723125265851 splits4 82861562864163 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard452, shard453, shard454, shard455⟩
private theorem shard457 : cover leaf 165723125265851 splits4 82861562786611 254926 := by decide +kernel
private theorem shard458 : cover leaf 165723125265851 splits4 82861562750193 254926 := by decide +kernel
private theorem shard459 : cover leaf 165723125265851 splits4 82861562640939 254926 := by decide +kernel
private theorem shard460 : cover leaf 165723125265851 splits4 82861562713775 254926 := by decide +kernel
private theorem shard456 : cover leaf 165723125265851 splits3 82861562640939 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562786611 254926 && (cover leaf 165723125265851 splits4 82861562750193 254926 && (cover leaf 165723125265851 splits4 82861562640939 254926 && (cover leaf 165723125265851 splits4 82861562713775 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard457, shard458, shard459, shard460⟩
private theorem shard462 : cover leaf 165723125265851 splits4 82861562777441 254926 := by decide +kernel
private theorem shard463 : cover leaf 165723125265851 splits4 82861562741023 254926 := by decide +kernel
private theorem shard464 : cover leaf 165723125265851 splits4 82861562886695 254926 := by decide +kernel
private theorem shard465 : cover leaf 165723125265851 splits4 82861562704605 254926 := by decide +kernel
private theorem shard461 : cover leaf 165723125265851 splits3 82861562668187 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562777441 254926 && (cover leaf 165723125265851 splits4 82861562741023 254926 && (cover leaf 165723125265851 splits4 82861562886695 254926 && (cover leaf 165723125265851 splits4 82861562704605 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard462, shard463, shard464, shard465⟩
private theorem shard467 : cover leaf 165723125265851 splits4 82861562768271 254926 := by decide +kernel
private theorem shard468 : cover leaf 165723125265851 splits4 82861562731853 254926 := by decide +kernel
private theorem shard469 : cover leaf 165723125265851 splits4 82861562877525 254926 := by decide +kernel
private theorem shard470 : cover leaf 165723125265851 splits4 82861562695435 254926 := by decide +kernel
private theorem shard466 : cover leaf 165723125265851 splits3 82861562659017 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562768271 254926 && (cover leaf 165723125265851 splits4 82861562731853 254926 && (cover leaf 165723125265851 splits4 82861562877525 254926 && (cover leaf 165723125265851 splits4 82861562695435 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard467, shard468, shard469, shard470⟩
private theorem shard472 : cover leaf 165723125265851 splits4 82861562693077 254926 := by decide +kernel
private theorem shard473 : cover leaf 165723125265851 splits4 82861562656659 254926 := by decide +kernel
private theorem shard474 : cover leaf 165723125265851 splits4 82861562802331 254926 := by decide +kernel
private theorem shard475 : cover leaf 165723125265851 splits4 82861562875167 254926 := by decide +kernel
private theorem shard471 : cover leaf 165723125265851 splits3 82861562656659 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562693077 254926 && (cover leaf 165723125265851 splits4 82861562656659 254926 && (cover leaf 165723125265851 splits4 82861562802331 254926 && (cover leaf 165723125265851 splits4 82861562875167 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard472, shard473, shard474, shard475⟩
private theorem shard477 : cover leaf 165723125265851 splits4 82861562815955 254926 := by decide +kernel
private theorem shard478 : cover leaf 165723125265851 splits4 82861562779537 254926 := by decide +kernel
private theorem shard479 : cover leaf 165723125265851 splits4 82861562670283 254926 := by decide +kernel
private theorem shard480 : cover leaf 165723125265851 splits4 82861562743119 254926 := by decide +kernel
private theorem shard476 : cover leaf 165723125265851 splits3 82861562633865 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562815955 254926 && (cover leaf 165723125265851 splits4 82861562779537 254926 && (cover leaf 165723125265851 splits4 82861562670283 254926 && (cover leaf 165723125265851 splits4 82861562743119 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard477, shard478, shard479, shard480⟩
private theorem shard482 : cover leaf 165723125265851 splits4 82861562683907 254926 := by decide +kernel
private theorem shard483 : cover leaf 165723125265851 splits4 82861562647489 254926 := by decide +kernel
private theorem shard484 : cover leaf 165723125265851 splits4 82861562793161 254926 := by decide +kernel
private theorem shard485 : cover leaf 165723125265851 splits4 82861562865997 254926 := by decide +kernel
private theorem shard481 : cover leaf 165723125265851 splits3 82861562647489 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562683907 254926 && (cover leaf 165723125265851 splits4 82861562647489 254926 && (cover leaf 165723125265851 splits4 82861562793161 254926 && (cover leaf 165723125265851 splits4 82861562865997 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard482, shard483, shard484, shard485⟩
theorem coverFrom115Prefix3 : cover leaf 165723125265851 splits2 82861562633079 262 := by
  apply cover_children
  change (cover leaf 165723125265851 splits3 82861562635961 36418 && (cover leaf 165723125265851 splits3 82861562642773 36418 && (cover leaf 165723125265851 splits3 82861562649585 36418 && (cover leaf 165723125265851 splits3 82861562663209 36418 && (cover leaf 165723125265851 splits3 82861562654039 36418 && (cover leaf 165723125265851 splits3 82861562635699 36418 && (cover leaf 165723125265851 splits3 82861562635437 36418 && (cover leaf 165723125265851 splits3 82861562655873 36418 && (cover leaf 165723125265851 splits3 82861562655611 36418 && (cover leaf 165723125265851 splits3 82861562664519 36418 && (cover leaf 165723125265851 splits3 82861562634913 36418 && (cover leaf 165723125265851 splits3 82861562641725 36418 && (cover leaf 165723125265851 splits3 82861562655349 36418 && (cover leaf 165723125265851 splits3 82861562639367 36418 && (cover leaf 165723125265851 splits3 82861562645917 36418 && (cover leaf 165723125265851 splits3 82861562663995 36418 && (cover leaf 165723125265851 splits3 82861562638843 36418 && (cover leaf 165723125265851 splits3 82861562645655 36418 && (cover leaf 165723125265851 splits3 82861562640939 36418 && (cover leaf 165723125265851 splits3 82861562668187 36418 && (cover leaf 165723125265851 splits3 82861562659017 36418 && (cover leaf 165723125265851 splits3 82861562656659 36418 && (cover leaf 165723125265851 splits3 82861562633865 36418 && (cover leaf 165723125265851 splits3 82861562647489 36418 && true)))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard366, shard371, shard376, shard381, shard386, shard391, shard396, shard401, shard406, shard411, shard416, shard421, shard426, shard431, shard436, shard441, shard446, shard451, shard456, shard461, shard466, shard471, shard476, shard481⟩
#print axioms coverFrom115Prefix3
end Sieve
