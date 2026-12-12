import CertificateFrom115Data
namespace Sieve
open Sieve.CertificateData115
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard609 : cover leaf 165723125265851 splits4 82861562786359 254926 := by decide +kernel
private theorem shard610 : cover leaf 165723125265851 splits4 82861562749941 254926 := by decide +kernel
private theorem shard611 : cover leaf 165723125265851 splits4 82861562640687 254926 := by decide +kernel
private theorem shard612 : cover leaf 165723125265851 splits4 82861562713523 254926 := by decide +kernel
private theorem shard608 : cover leaf 165723125265851 splits3 82861562640687 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562786359 254926 && (cover leaf 165723125265851 splits4 82861562749941 254926 && (cover leaf 165723125265851 splits4 82861562640687 254926 && (cover leaf 165723125265851 splits4 82861562713523 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard609, shard610, shard611, shard612⟩
private theorem shard614 : cover leaf 165723125265851 splits4 82861562720335 254926 := by decide +kernel
private theorem shard615 : cover leaf 165723125265851 splits4 82861562683917 254926 := by decide +kernel
private theorem shard616 : cover leaf 165723125265851 splits4 82861562829589 254926 := by decide +kernel
private theorem shard617 : cover leaf 165723125265851 splits4 82861562647499 254926 := by decide +kernel
private theorem shard613 : cover leaf 165723125265851 splits3 82861562647499 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562720335 254926 && (cover leaf 165723125265851 splits4 82861562683917 254926 && (cover leaf 165723125265851 splits4 82861562829589 254926 && (cover leaf 165723125265851 splits4 82861562647499 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard614, shard615, shard616, shard617⟩
private theorem shard619 : cover leaf 165723125265851 splits4 82861562654311 254926 := by decide +kernel
private theorem shard620 : cover leaf 165723125265851 splits4 82861562872819 254926 := by decide +kernel
private theorem shard621 : cover leaf 165723125265851 splits4 82861562763565 254926 := by decide +kernel
private theorem shard622 : cover leaf 165723125265851 splits4 82861562836401 254926 := by decide +kernel
private theorem shard618 : cover leaf 165723125265851 splits3 82861562654311 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562654311 254926 && (cover leaf 165723125265851 splits4 82861562872819 254926 && (cover leaf 165723125265851 splits4 82861562763565 254926 && (cover leaf 165723125265851 splits4 82861562836401 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard619, shard620, shard621, shard622⟩
private theorem shard624 : cover leaf 165723125265851 splits4 82861562777189 254926 := by decide +kernel
private theorem shard625 : cover leaf 165723125265851 splits4 82861562740771 254926 := by decide +kernel
private theorem shard626 : cover leaf 165723125265851 splits4 82861562886443 254926 := by decide +kernel
private theorem shard627 : cover leaf 165723125265851 splits4 82861562704353 254926 := by decide +kernel
private theorem shard623 : cover leaf 165723125265851 splits3 82861562667935 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562777189 254926 && (cover leaf 165723125265851 splits4 82861562740771 254926 && (cover leaf 165723125265851 splits4 82861562886443 254926 && (cover leaf 165723125265851 splits4 82861562704353 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard624, shard625, shard626, shard627⟩
private theorem shard629 : cover leaf 165723125265851 splits4 82861562768019 254926 := by decide +kernel
private theorem shard630 : cover leaf 165723125265851 splits4 82861562731601 254926 := by decide +kernel
private theorem shard631 : cover leaf 165723125265851 splits4 82861562877273 254926 := by decide +kernel
private theorem shard632 : cover leaf 165723125265851 splits4 82861562695183 254926 := by decide +kernel
private theorem shard628 : cover leaf 165723125265851 splits3 82861562658765 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562768019 254926 && (cover leaf 165723125265851 splits4 82861562731601 254926 && (cover leaf 165723125265851 splits4 82861562877273 254926 && (cover leaf 165723125265851 splits4 82861562695183 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard629, shard630, shard631, shard632⟩
private theorem shard634 : cover leaf 165723125265851 splits4 82861562749679 254926 := by decide +kernel
private theorem shard635 : cover leaf 165723125265851 splits4 82861562713261 254926 := by decide +kernel
private theorem shard636 : cover leaf 165723125265851 splits4 82861562858933 254926 := by decide +kernel
private theorem shard637 : cover leaf 165723125265851 splits4 82861562676843 254926 := by decide +kernel
private theorem shard633 : cover leaf 165723125265851 splits3 82861562640425 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562749679 254926 && (cover leaf 165723125265851 splits4 82861562713261 254926 && (cover leaf 165723125265851 splits4 82861562858933 254926 && (cover leaf 165723125265851 splits4 82861562676843 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard634, shard635, shard636, shard637⟩
private theorem shard639 : cover leaf 165723125265851 splits4 82861562712999 254926 := by decide +kernel
private theorem shard640 : cover leaf 165723125265851 splits4 82861562676581 254926 := by decide +kernel
private theorem shard641 : cover leaf 165723125265851 splits4 82861562822253 254926 := by decide +kernel
private theorem shard642 : cover leaf 165723125265851 splits4 82861562640163 254926 := by decide +kernel
private theorem shard638 : cover leaf 165723125265851 splits3 82861562640163 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562712999 254926 && (cover leaf 165723125265851 splits4 82861562676581 254926 && (cover leaf 165723125265851 splits4 82861562822253 254926 && (cover leaf 165723125265851 splits4 82861562640163 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard639, shard640, shard641, shard642⟩
private theorem shard644 : cover leaf 165723125265851 splits4 82861562769853 254926 := by decide +kernel
private theorem shard645 : cover leaf 165723125265851 splits4 82861562733435 254926 := by decide +kernel
private theorem shard646 : cover leaf 165723125265851 splits4 82861562879107 254926 := by decide +kernel
private theorem shard647 : cover leaf 165723125265851 splits4 82861562697017 254926 := by decide +kernel
private theorem shard643 : cover leaf 165723125265851 splits3 82861562660599 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562769853 254926 && (cover leaf 165723125265851 splits4 82861562733435 254926 && (cover leaf 165723125265851 splits4 82861562879107 254926 && (cover leaf 165723125265851 splits4 82861562697017 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard644, shard645, shard646, shard647⟩
private theorem shard649 : cover leaf 165723125265851 splits4 82861562733173 254926 := by decide +kernel
private theorem shard650 : cover leaf 165723125265851 splits4 82861562696755 254926 := by decide +kernel
private theorem shard651 : cover leaf 165723125265851 splits4 82861562842427 254926 := by decide +kernel
private theorem shard652 : cover leaf 165723125265851 splits4 82861562660337 254926 := by decide +kernel
private theorem shard648 : cover leaf 165723125265851 splits3 82861562660337 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562733173 254926 && (cover leaf 165723125265851 splits4 82861562696755 254926 && (cover leaf 165723125265851 splits4 82861562842427 254926 && (cover leaf 165723125265851 splits4 82861562660337 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard649, shard650, shard651, shard652⟩
private theorem shard654 : cover leaf 165723125265851 splits4 82861562705663 254926 := by decide +kernel
private theorem shard655 : cover leaf 165723125265851 splits4 82861562669245 254926 := by decide +kernel
private theorem shard656 : cover leaf 165723125265851 splits4 82861562814917 254926 := by decide +kernel
private theorem shard657 : cover leaf 165723125265851 splits4 82861562887753 254926 := by decide +kernel
private theorem shard653 : cover leaf 165723125265851 splits3 82861562669245 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562705663 254926 && (cover leaf 165723125265851 splits4 82861562669245 254926 && (cover leaf 165723125265851 splits4 82861562814917 254926 && (cover leaf 165723125265851 splits4 82861562887753 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard654, shard655, shard656, shard657⟩
private theorem shard659 : cover leaf 165723125265851 splits4 82861562639639 254926 := by decide +kernel
private theorem shard660 : cover leaf 165723125265851 splits4 82861562858147 254926 := by decide +kernel
private theorem shard661 : cover leaf 165723125265851 splits4 82861562748893 254926 := by decide +kernel
private theorem shard662 : cover leaf 165723125265851 splits4 82861562821729 254926 := by decide +kernel
private theorem shard658 : cover leaf 165723125265851 splits3 82861562639639 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562639639 254926 && (cover leaf 165723125265851 splits4 82861562858147 254926 && (cover leaf 165723125265851 splits4 82861562748893 254926 && (cover leaf 165723125265851 splits4 82861562821729 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard659, shard660, shard661, shard662⟩
private theorem shard664 : cover leaf 165723125265851 splits4 82861562828541 254926 := by decide +kernel
private theorem shard665 : cover leaf 165723125265851 splits4 82861562792123 254926 := by decide +kernel
private theorem shard666 : cover leaf 165723125265851 splits4 82861562682869 254926 := by decide +kernel
private theorem shard667 : cover leaf 165723125265851 splits4 82861562755705 254926 := by decide +kernel
private theorem shard663 : cover leaf 165723125265851 splits3 82861562646451 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562828541 254926 && (cover leaf 165723125265851 splits4 82861562792123 254926 && (cover leaf 165723125265851 splits4 82861562682869 254926 && (cover leaf 165723125265851 splits4 82861562755705 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard664, shard665, shard666, shard667⟩
private theorem shard669 : cover leaf 165723125265851 splits4 82861562696493 254926 := by decide +kernel
private theorem shard670 : cover leaf 165723125265851 splits4 82861562660075 254926 := by decide +kernel
private theorem shard671 : cover leaf 165723125265851 splits4 82861562805747 254926 := by decide +kernel
private theorem shard672 : cover leaf 165723125265851 splits4 82861562878583 254926 := by decide +kernel
private theorem shard668 : cover leaf 165723125265851 splits3 82861562660075 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562696493 254926 && (cover leaf 165723125265851 splits4 82861562660075 254926 && (cover leaf 165723125265851 splits4 82861562805747 254926 && (cover leaf 165723125265851 splits4 82861562878583 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard669, shard670, shard671, shard672⟩
private theorem shard674 : cover leaf 165723125265851 splits4 82861562753347 254926 := by decide +kernel
private theorem shard675 : cover leaf 165723125265851 splits4 82861562716929 254926 := by decide +kernel
private theorem shard676 : cover leaf 165723125265851 splits4 82861562862601 254926 := by decide +kernel
private theorem shard677 : cover leaf 165723125265851 splits4 82861562680511 254926 := by decide +kernel
private theorem shard673 : cover leaf 165723125265851 splits3 82861562644093 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562753347 254926 && (cover leaf 165723125265851 splits4 82861562716929 254926 && (cover leaf 165723125265851 splits4 82861562862601 254926 && (cover leaf 165723125265851 splits4 82861562680511 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard674, shard675, shard676, shard677⟩
private theorem shard679 : cover leaf 165723125265851 splits4 82861562650643 254926 := by decide +kernel
private theorem shard680 : cover leaf 165723125265851 splits4 82861562869151 254926 := by decide +kernel
private theorem shard681 : cover leaf 165723125265851 splits4 82861562759897 254926 := by decide +kernel
private theorem shard682 : cover leaf 165723125265851 splits4 82861562832733 254926 := by decide +kernel
private theorem shard678 : cover leaf 165723125265851 splits3 82861562650643 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562650643 254926 && (cover leaf 165723125265851 splits4 82861562869151 254926 && (cover leaf 165723125265851 splits4 82861562759897 254926 && (cover leaf 165723125265851 splits4 82861562832733 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard679, shard680, shard681, shard682⟩
private theorem shard684 : cover leaf 165723125265851 splits4 82861562887229 254926 := by decide +kernel
private theorem shard685 : cover leaf 165723125265851 splits4 82861562850811 254926 := by decide +kernel
private theorem shard686 : cover leaf 165723125265851 splits4 82861562741557 254926 := by decide +kernel
private theorem shard687 : cover leaf 165723125265851 splits4 82861562814393 254926 := by decide +kernel
private theorem shard683 : cover leaf 165723125265851 splits3 82861562668721 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562887229 254926 && (cover leaf 165723125265851 splits4 82861562850811 254926 && (cover leaf 165723125265851 splits4 82861562741557 254926 && (cover leaf 165723125265851 splits4 82861562814393 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard684, shard685, shard686, shard687⟩
private theorem shard689 : cover leaf 165723125265851 splits4 82861562679987 254926 := by decide +kernel
private theorem shard690 : cover leaf 165723125265851 splits4 82861562643569 254926 := by decide +kernel
private theorem shard691 : cover leaf 165723125265851 splits4 82861562789241 254926 := by decide +kernel
private theorem shard692 : cover leaf 165723125265851 splits4 82861562862077 254926 := by decide +kernel
private theorem shard688 : cover leaf 165723125265851 splits3 82861562643569 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562679987 254926 && (cover leaf 165723125265851 splits4 82861562643569 254926 && (cover leaf 165723125265851 splits4 82861562789241 254926 && (cover leaf 165723125265851 splits4 82861562862077 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard689, shard690, shard691, shard692⟩
private theorem shard694 : cover leaf 165723125265851 splits4 82861562868889 254926 := by decide +kernel
private theorem shard695 : cover leaf 165723125265851 splits4 82861562832471 254926 := by decide +kernel
private theorem shard696 : cover leaf 165723125265851 splits4 82861562723217 254926 := by decide +kernel
private theorem shard697 : cover leaf 165723125265851 splits4 82861562796053 254926 := by decide +kernel
private theorem shard693 : cover leaf 165723125265851 splits3 82861562650381 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562868889 254926 && (cover leaf 165723125265851 splits4 82861562832471 254926 && (cover leaf 165723125265851 splits4 82861562723217 254926 && (cover leaf 165723125265851 splits4 82861562796053 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard694, shard695, shard696, shard697⟩
private theorem shard699 : cover leaf 165723125265851 splits4 82861562718501 254926 := by decide +kernel
private theorem shard700 : cover leaf 165723125265851 splits4 82861562682083 254926 := by decide +kernel
private theorem shard701 : cover leaf 165723125265851 splits4 82861562827755 254926 := by decide +kernel
private theorem shard702 : cover leaf 165723125265851 splits4 82861562645665 254926 := by decide +kernel
private theorem shard698 : cover leaf 165723125265851 splits3 82861562645665 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562718501 254926 && (cover leaf 165723125265851 splits4 82861562682083 254926 && (cover leaf 165723125265851 splits4 82861562827755 254926 && (cover leaf 165723125265851 splits4 82861562645665 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard699, shard700, shard701, shard702⟩
private theorem shard704 : cover leaf 165723125265851 splits4 82861562709331 254926 := by decide +kernel
private theorem shard705 : cover leaf 165723125265851 splits4 82861562672913 254926 := by decide +kernel
private theorem shard706 : cover leaf 165723125265851 splits4 82861562818585 254926 := by decide +kernel
private theorem shard707 : cover leaf 165723125265851 splits4 82861562636495 254926 := by decide +kernel
private theorem shard703 : cover leaf 165723125265851 splits3 82861562636495 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562709331 254926 && (cover leaf 165723125265851 splits4 82861562672913 254926 && (cover leaf 165723125265851 splits4 82861562818585 254926 && (cover leaf 165723125265851 splits4 82861562636495 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard704, shard705, shard706, shard707⟩
private theorem shard709 : cover leaf 165723125265851 splits4 82861562700161 254926 := by decide +kernel
private theorem shard710 : cover leaf 165723125265851 splits4 82861562663743 254926 := by decide +kernel
private theorem shard711 : cover leaf 165723125265851 splits4 82861562809415 254926 := by decide +kernel
private theorem shard712 : cover leaf 165723125265851 splits4 82861562882251 254926 := by decide +kernel
private theorem shard708 : cover leaf 165723125265851 splits3 82861562663743 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562700161 254926 && (cover leaf 165723125265851 splits4 82861562663743 254926 && (cover leaf 165723125265851 splits4 82861562809415 254926 && (cover leaf 165723125265851 splits4 82861562882251 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard709, shard710, shard711, shard712⟩
private theorem shard714 : cover leaf 165723125265851 splits4 82861562879893 254926 := by decide +kernel
private theorem shard715 : cover leaf 165723125265851 splits4 82861562843475 254926 := by decide +kernel
private theorem shard716 : cover leaf 165723125265851 splits4 82861562734221 254926 := by decide +kernel
private theorem shard717 : cover leaf 165723125265851 splits4 82861562807057 254926 := by decide +kernel
private theorem shard713 : cover leaf 165723125265851 splits3 82861562661385 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562879893 254926 && (cover leaf 165723125265851 splits4 82861562843475 254926 && (cover leaf 165723125265851 splits4 82861562734221 254926 && (cover leaf 165723125265851 splits4 82861562807057 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard714, shard715, shard716, shard717⟩
private theorem shard719 : cover leaf 165723125265851 splits4 82861562747845 254926 := by decide +kernel
private theorem shard720 : cover leaf 165723125265851 splits4 82861562711427 254926 := by decide +kernel
private theorem shard721 : cover leaf 165723125265851 splits4 82861562857099 254926 := by decide +kernel
private theorem shard722 : cover leaf 165723125265851 splits4 82861562675009 254926 := by decide +kernel
private theorem shard718 : cover leaf 165723125265851 splits3 82861562638591 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562747845 254926 && (cover leaf 165723125265851 splits4 82861562711427 254926 && (cover leaf 165723125265851 splits4 82861562857099 254926 && (cover leaf 165723125265851 splits4 82861562675009 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard719, shard720, shard721, shard722⟩
private theorem shard724 : cover leaf 165723125265851 splits4 82861562870723 254926 := by decide +kernel
private theorem shard725 : cover leaf 165723125265851 splits4 82861562834305 254926 := by decide +kernel
private theorem shard726 : cover leaf 165723125265851 splits4 82861562725051 254926 := by decide +kernel
private theorem shard727 : cover leaf 165723125265851 splits4 82861562797887 254926 := by decide +kernel
private theorem shard723 : cover leaf 165723125265851 splits3 82861562652215 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562870723 254926 && (cover leaf 165723125265851 splits4 82861562834305 254926 && (cover leaf 165723125265851 splits4 82861562725051 254926 && (cover leaf 165723125265851 splits4 82861562797887 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard724, shard725, shard726, shard727⟩
theorem coverFrom115Prefix5 : cover leaf 165723125265851 splits2 82861562633089 262 := by
  apply cover_children
  change (cover leaf 165723125265851 splits3 82861562640687 36418 && (cover leaf 165723125265851 splits3 82861562647499 36418 && (cover leaf 165723125265851 splits3 82861562654311 36418 && (cover leaf 165723125265851 splits3 82861562667935 36418 && (cover leaf 165723125265851 splits3 82861562658765 36418 && (cover leaf 165723125265851 splits3 82861562640425 36418 && (cover leaf 165723125265851 splits3 82861562640163 36418 && (cover leaf 165723125265851 splits3 82861562660599 36418 && (cover leaf 165723125265851 splits3 82861562660337 36418 && (cover leaf 165723125265851 splits3 82861562669245 36418 && (cover leaf 165723125265851 splits3 82861562639639 36418 && (cover leaf 165723125265851 splits3 82861562646451 36418 && (cover leaf 165723125265851 splits3 82861562660075 36418 && (cover leaf 165723125265851 splits3 82861562644093 36418 && (cover leaf 165723125265851 splits3 82861562650643 36418 && (cover leaf 165723125265851 splits3 82861562668721 36418 && (cover leaf 165723125265851 splits3 82861562643569 36418 && (cover leaf 165723125265851 splits3 82861562650381 36418 && (cover leaf 165723125265851 splits3 82861562645665 36418 && (cover leaf 165723125265851 splits3 82861562636495 36418 && (cover leaf 165723125265851 splits3 82861562663743 36418 && (cover leaf 165723125265851 splits3 82861562661385 36418 && (cover leaf 165723125265851 splits3 82861562638591 36418 && (cover leaf 165723125265851 splits3 82861562652215 36418 && true)))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard608, shard613, shard618, shard623, shard628, shard633, shard638, shard643, shard648, shard653, shard658, shard663, shard668, shard673, shard678, shard683, shard688, shard693, shard698, shard703, shard708, shard713, shard718, shard723⟩
#print axioms coverFrom115Prefix5
end Sieve
