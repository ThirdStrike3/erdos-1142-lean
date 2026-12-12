import CertificateFrom115Data
namespace Sieve
open Sieve.CertificateData115
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard730 : cover leaf 165723125265851 splits4 82861562731871 254926 := by decide +kernel
private theorem shard731 : cover leaf 165723125265851 splits4 82861562695453 254926 := by decide +kernel
private theorem shard732 : cover leaf 165723125265851 splits4 82861562841125 254926 := by decide +kernel
private theorem shard733 : cover leaf 165723125265851 splits4 82861562659035 254926 := by decide +kernel
private theorem shard729 : cover leaf 165723125265851 splits3 82861562659035 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562731871 254926 && (cover leaf 165723125265851 splits4 82861562695453 254926 && (cover leaf 165723125265851 splits4 82861562841125 254926 && (cover leaf 165723125265851 splits4 82861562659035 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard730, shard731, shard732, shard733⟩
private theorem shard735 : cover leaf 165723125265851 splits4 82861562665847 254926 := by decide +kernel
private theorem shard736 : cover leaf 165723125265851 splits4 82861562884355 254926 := by decide +kernel
private theorem shard737 : cover leaf 165723125265851 splits4 82861562775101 254926 := by decide +kernel
private theorem shard738 : cover leaf 165723125265851 splits4 82861562847937 254926 := by decide +kernel
private theorem shard734 : cover leaf 165723125265851 splits3 82861562665847 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562665847 254926 && (cover leaf 165723125265851 splits4 82861562884355 254926 && (cover leaf 165723125265851 splits4 82861562775101 254926 && (cover leaf 165723125265851 splits4 82861562847937 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard735, shard736, shard737, shard738⟩
private theorem shard740 : cover leaf 165723125265851 splits4 82861562854749 254926 := by decide +kernel
private theorem shard741 : cover leaf 165723125265851 splits4 82861562818331 254926 := by decide +kernel
private theorem shard742 : cover leaf 165723125265851 splits4 82861562709077 254926 := by decide +kernel
private theorem shard743 : cover leaf 165723125265851 splits4 82861562781913 254926 := by decide +kernel
private theorem shard739 : cover leaf 165723125265851 splits3 82861562636241 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562854749 254926 && (cover leaf 165723125265851 splits4 82861562818331 254926 && (cover leaf 165723125265851 splits4 82861562709077 254926 && (cover leaf 165723125265851 splits4 82861562781913 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard740, shard741, shard742, shard743⟩
private theorem shard745 : cover leaf 165723125265851 splits4 82861562722701 254926 := by decide +kernel
private theorem shard746 : cover leaf 165723125265851 splits4 82861562686283 254926 := by decide +kernel
private theorem shard747 : cover leaf 165723125265851 splits4 82861562831955 254926 := by decide +kernel
private theorem shard748 : cover leaf 165723125265851 splits4 82861562649865 254926 := by decide +kernel
private theorem shard744 : cover leaf 165723125265851 splits3 82861562649865 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562722701 254926 && (cover leaf 165723125265851 splits4 82861562686283 254926 && (cover leaf 165723125265851 splits4 82861562831955 254926 && (cover leaf 165723125265851 splits4 82861562649865 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard745, shard746, shard747, shard748⟩
private theorem shard750 : cover leaf 165723125265851 splits4 82861562713531 254926 := by decide +kernel
private theorem shard751 : cover leaf 165723125265851 splits4 82861562677113 254926 := by decide +kernel
private theorem shard752 : cover leaf 165723125265851 splits4 82861562822785 254926 := by decide +kernel
private theorem shard753 : cover leaf 165723125265851 splits4 82861562640695 254926 := by decide +kernel
private theorem shard749 : cover leaf 165723125265851 splits3 82861562640695 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562713531 254926 && (cover leaf 165723125265851 splits4 82861562677113 254926 && (cover leaf 165723125265851 splits4 82861562822785 254926 && (cover leaf 165723125265851 splits4 82861562640695 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard750, shard751, shard752, shard753⟩
private theorem shard755 : cover leaf 165723125265851 splits4 82861562695191 254926 := by decide +kernel
private theorem shard756 : cover leaf 165723125265851 splits4 82861562658773 254926 := by decide +kernel
private theorem shard757 : cover leaf 165723125265851 splits4 82861562804445 254926 := by decide +kernel
private theorem shard758 : cover leaf 165723125265851 splits4 82861562877281 254926 := by decide +kernel
private theorem shard754 : cover leaf 165723125265851 splits3 82861562658773 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562695191 254926 && (cover leaf 165723125265851 splits4 82861562658773 254926 && (cover leaf 165723125265851 splits4 82861562804445 254926 && (cover leaf 165723125265851 splits4 82861562877281 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard755, shard756, shard757, shard758⟩
private theorem shard760 : cover leaf 165723125265851 splits4 82861562658511 254926 := by decide +kernel
private theorem shard761 : cover leaf 165723125265851 splits4 82861562877019 254926 := by decide +kernel
private theorem shard762 : cover leaf 165723125265851 splits4 82861562767765 254926 := by decide +kernel
private theorem shard763 : cover leaf 165723125265851 splits4 82861562840601 254926 := by decide +kernel
private theorem shard759 : cover leaf 165723125265851 splits3 82861562658511 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562658511 254926 && (cover leaf 165723125265851 splits4 82861562877019 254926 && (cover leaf 165723125265851 splits4 82861562767765 254926 && (cover leaf 165723125265851 splits4 82861562840601 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard760, shard761, shard762, shard763⟩
private theorem shard765 : cover leaf 165723125265851 splits4 82861562715365 254926 := by decide +kernel
private theorem shard766 : cover leaf 165723125265851 splits4 82861562678947 254926 := by decide +kernel
private theorem shard767 : cover leaf 165723125265851 splits4 82861562824619 254926 := by decide +kernel
private theorem shard768 : cover leaf 165723125265851 splits4 82861562642529 254926 := by decide +kernel
private theorem shard764 : cover leaf 165723125265851 splits3 82861562642529 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562715365 254926 && (cover leaf 165723125265851 splits4 82861562678947 254926 && (cover leaf 165723125265851 splits4 82861562824619 254926 && (cover leaf 165723125265851 splits4 82861562642529 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard765, shard766, shard767, shard768⟩
private theorem shard770 : cover leaf 165723125265851 splits4 82861562678685 254926 := by decide +kernel
private theorem shard771 : cover leaf 165723125265851 splits4 82861562642267 254926 := by decide +kernel
private theorem shard772 : cover leaf 165723125265851 splits4 82861562787939 254926 := by decide +kernel
private theorem shard773 : cover leaf 165723125265851 splits4 82861562860775 254926 := by decide +kernel
private theorem shard769 : cover leaf 165723125265851 splits3 82861562642267 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562678685 254926 && (cover leaf 165723125265851 splits4 82861562642267 254926 && (cover leaf 165723125265851 splits4 82861562787939 254926 && (cover leaf 165723125265851 splits4 82861562860775 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard770, shard771, shard772, shard773⟩
private theorem shard775 : cover leaf 165723125265851 splits4 82861562651175 254926 := by decide +kernel
private theorem shard776 : cover leaf 165723125265851 splits4 82861562869683 254926 := by decide +kernel
private theorem shard777 : cover leaf 165723125265851 splits4 82861562760429 254926 := by decide +kernel
private theorem shard778 : cover leaf 165723125265851 splits4 82861562833265 254926 := by decide +kernel
private theorem shard774 : cover leaf 165723125265851 splits3 82861562651175 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562651175 254926 && (cover leaf 165723125265851 splits4 82861562869683 254926 && (cover leaf 165723125265851 splits4 82861562760429 254926 && (cover leaf 165723125265851 splits4 82861562833265 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard775, shard776, shard777, shard778⟩
private theorem shard780 : cover leaf 165723125265851 splits4 82861562840077 254926 := by decide +kernel
private theorem shard781 : cover leaf 165723125265851 splits4 82861562803659 254926 := by decide +kernel
private theorem shard782 : cover leaf 165723125265851 splits4 82861562694405 254926 := by decide +kernel
private theorem shard783 : cover leaf 165723125265851 splits4 82861562767241 254926 := by decide +kernel
private theorem shard779 : cover leaf 165723125265851 splits3 82861562657987 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562840077 254926 && (cover leaf 165723125265851 splits4 82861562803659 254926 && (cover leaf 165723125265851 splits4 82861562694405 254926 && (cover leaf 165723125265851 splits4 82861562767241 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard780, shard781, shard782, shard783⟩
private theorem shard785 : cover leaf 165723125265851 splits4 82861562774053 254926 := by decide +kernel
private theorem shard786 : cover leaf 165723125265851 splits4 82861562737635 254926 := by decide +kernel
private theorem shard787 : cover leaf 165723125265851 splits4 82861562883307 254926 := by decide +kernel
private theorem shard788 : cover leaf 165723125265851 splits4 82861562701217 254926 := by decide +kernel
private theorem shard784 : cover leaf 165723125265851 splits3 82861562664799 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562774053 254926 && (cover leaf 165723125265851 splits4 82861562737635 254926 && (cover leaf 165723125265851 splits4 82861562883307 254926 && (cover leaf 165723125265851 splits4 82861562701217 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard785, shard786, shard787, shard788⟩
private theorem shard790 : cover leaf 165723125265851 splits4 82861562642005 254926 := by decide +kernel
private theorem shard791 : cover leaf 165723125265851 splits4 82861562860513 254926 := by decide +kernel
private theorem shard792 : cover leaf 165723125265851 splits4 82861562751259 254926 := by decide +kernel
private theorem shard793 : cover leaf 165723125265851 splits4 82861562824095 254926 := by decide +kernel
private theorem shard789 : cover leaf 165723125265851 splits3 82861562642005 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562642005 254926 && (cover leaf 165723125265851 splits4 82861562860513 254926 && (cover leaf 165723125265851 splits4 82861562751259 254926 && (cover leaf 165723125265851 splits4 82861562824095 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard790, shard791, shard792, shard793⟩
private theorem shard795 : cover leaf 165723125265851 splits4 82861562698859 254926 := by decide +kernel
private theorem shard796 : cover leaf 165723125265851 splits4 82861562662441 254926 := by decide +kernel
private theorem shard797 : cover leaf 165723125265851 splits4 82861562808113 254926 := by decide +kernel
private theorem shard798 : cover leaf 165723125265851 splits4 82861562880949 254926 := by decide +kernel
private theorem shard794 : cover leaf 165723125265851 splits3 82861562662441 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562698859 254926 && (cover leaf 165723125265851 splits4 82861562662441 254926 && (cover leaf 165723125265851 splits4 82861562808113 254926 && (cover leaf 165723125265851 splits4 82861562880949 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard795, shard796, shard797, shard798⟩
private theorem shard800 : cover leaf 165723125265851 splits4 82861562851081 254926 := by decide +kernel
private theorem shard801 : cover leaf 165723125265851 splits4 82861562814663 254926 := by decide +kernel
private theorem shard802 : cover leaf 165723125265851 splits4 82861562705409 254926 := by decide +kernel
private theorem shard803 : cover leaf 165723125265851 splits4 82861562778245 254926 := by decide +kernel
private theorem shard799 : cover leaf 165723125265851 splits3 82861562668991 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562851081 254926 && (cover leaf 165723125265851 splits4 82861562814663 254926 && (cover leaf 165723125265851 splits4 82861562705409 254926 && (cover leaf 165723125265851 splits4 82861562778245 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard800, shard801, shard802, shard803⟩
private theorem shard805 : cover leaf 165723125265851 splits4 82861562832741 254926 := by decide +kernel
private theorem shard806 : cover leaf 165723125265851 splits4 82861562796323 254926 := by decide +kernel
private theorem shard807 : cover leaf 165723125265851 splits4 82861562687069 254926 := by decide +kernel
private theorem shard808 : cover leaf 165723125265851 splits4 82861562759905 254926 := by decide +kernel
private theorem shard804 : cover leaf 165723125265851 splits3 82861562650651 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562832741 254926 && (cover leaf 165723125265851 splits4 82861562796323 254926 && (cover leaf 165723125265851 splits4 82861562687069 254926 && (cover leaf 165723125265851 splits4 82861562759905 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard805, shard806, shard807, shard808⟩
private theorem shard810 : cover leaf 165723125265851 splits4 82861562880425 254926 := by decide +kernel
private theorem shard811 : cover leaf 165723125265851 splits4 82861562844007 254926 := by decide +kernel
private theorem shard812 : cover leaf 165723125265851 splits4 82861562734753 254926 := by decide +kernel
private theorem shard813 : cover leaf 165723125265851 splits4 82861562807589 254926 := by decide +kernel
private theorem shard809 : cover leaf 165723125265851 splits3 82861562661917 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562880425 254926 && (cover leaf 165723125265851 splits4 82861562844007 254926 && (cover leaf 165723125265851 splits4 82861562734753 254926 && (cover leaf 165723125265851 splits4 82861562807589 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard810, shard811, shard812, shard813⟩
private theorem shard815 : cover leaf 165723125265851 splits4 82861562814401 254926 := by decide +kernel
private theorem shard816 : cover leaf 165723125265851 splits4 82861562777983 254926 := by decide +kernel
private theorem shard817 : cover leaf 165723125265851 splits4 82861562668729 254926 := by decide +kernel
private theorem shard818 : cover leaf 165723125265851 splits4 82861562741565 254926 := by decide +kernel
private theorem shard814 : cover leaf 165723125265851 splits3 82861562668729 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562814401 254926 && (cover leaf 165723125265851 splits4 82861562777983 254926 && (cover leaf 165723125265851 splits4 82861562668729 254926 && (cover leaf 165723125265851 splits4 82861562741565 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard815, shard816, shard817, shard818⟩
private theorem shard820 : cover leaf 165723125265851 splits4 82861562664013 254926 := by decide +kernel
private theorem shard821 : cover leaf 165723125265851 splits4 82861562882521 254926 := by decide +kernel
private theorem shard822 : cover leaf 165723125265851 splits4 82861562773267 254926 := by decide +kernel
private theorem shard823 : cover leaf 165723125265851 splits4 82861562846103 254926 := by decide +kernel
private theorem shard819 : cover leaf 165723125265851 splits3 82861562664013 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562664013 254926 && (cover leaf 165723125265851 splits4 82861562882521 254926 && (cover leaf 165723125265851 splits4 82861562773267 254926 && (cover leaf 165723125265851 splits4 82861562846103 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard820, shard821, shard822, shard823⟩
private theorem shard825 : cover leaf 165723125265851 splits4 82861562654843 254926 := by decide +kernel
private theorem shard826 : cover leaf 165723125265851 splits4 82861562873351 254926 := by decide +kernel
private theorem shard827 : cover leaf 165723125265851 splits4 82861562764097 254926 := by decide +kernel
private theorem shard828 : cover leaf 165723125265851 splits4 82861562836933 254926 := by decide +kernel
private theorem shard824 : cover leaf 165723125265851 splits3 82861562654843 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562654843 254926 && (cover leaf 165723125265851 splits4 82861562873351 254926 && (cover leaf 165723125265851 splits4 82861562764097 254926 && (cover leaf 165723125265851 splits4 82861562836933 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard825, shard826, shard827, shard828⟩
private theorem shard830 : cover leaf 165723125265851 splits4 82861562645673 254926 := by decide +kernel
private theorem shard831 : cover leaf 165723125265851 splits4 82861562864181 254926 := by decide +kernel
private theorem shard832 : cover leaf 165723125265851 splits4 82861562754927 254926 := by decide +kernel
private theorem shard833 : cover leaf 165723125265851 splits4 82861562827763 254926 := by decide +kernel
private theorem shard829 : cover leaf 165723125265851 splits3 82861562645673 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562645673 254926 && (cover leaf 165723125265851 splits4 82861562864181 254926 && (cover leaf 165723125265851 splits4 82861562754927 254926 && (cover leaf 165723125265851 splits4 82861562827763 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard830, shard831, shard832, shard833⟩
private theorem shard835 : cover leaf 165723125265851 splits4 82861562825405 254926 := by decide +kernel
private theorem shard836 : cover leaf 165723125265851 splits4 82861562788987 254926 := by decide +kernel
private theorem shard837 : cover leaf 165723125265851 splits4 82861562679733 254926 := by decide +kernel
private theorem shard838 : cover leaf 165723125265851 splits4 82861562752569 254926 := by decide +kernel
private theorem shard834 : cover leaf 165723125265851 splits3 82861562643315 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562825405 254926 && (cover leaf 165723125265851 splits4 82861562788987 254926 && (cover leaf 165723125265851 splits4 82861562679733 254926 && (cover leaf 165723125265851 splits4 82861562752569 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard835, shard836, shard837, shard838⟩
private theorem shard840 : cover leaf 165723125265851 splits4 82861562693357 254926 := by decide +kernel
private theorem shard841 : cover leaf 165723125265851 splits4 82861562656939 254926 := by decide +kernel
private theorem shard842 : cover leaf 165723125265851 splits4 82861562802611 254926 := by decide +kernel
private theorem shard843 : cover leaf 165723125265851 splits4 82861562875447 254926 := by decide +kernel
private theorem shard839 : cover leaf 165723125265851 splits3 82861562656939 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562693357 254926 && (cover leaf 165723125265851 splits4 82861562656939 254926 && (cover leaf 165723125265851 splits4 82861562802611 254926 && (cover leaf 165723125265851 splits4 82861562875447 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard840, shard841, shard842, shard843⟩
private theorem shard845 : cover leaf 165723125265851 splits4 82861562816235 254926 := by decide +kernel
private theorem shard846 : cover leaf 165723125265851 splits4 82861562779817 254926 := by decide +kernel
private theorem shard847 : cover leaf 165723125265851 splits4 82861562670563 254926 := by decide +kernel
private theorem shard848 : cover leaf 165723125265851 splits4 82861562743399 254926 := by decide +kernel
private theorem shard844 : cover leaf 165723125265851 splits3 82861562634145 36418 := by
  apply cover_children
  change (cover leaf 165723125265851 splits4 82861562816235 254926 && (cover leaf 165723125265851 splits4 82861562779817 254926 && (cover leaf 165723125265851 splits4 82861562670563 254926 && (cover leaf 165723125265851 splits4 82861562743399 254926 && true)))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard845, shard846, shard847, shard848⟩
theorem coverFrom115Prefix6 : cover leaf 165723125265851 splits2 82861562633097 262 := by
  apply cover_children
  change (cover leaf 165723125265851 splits3 82861562659035 36418 && (cover leaf 165723125265851 splits3 82861562665847 36418 && (cover leaf 165723125265851 splits3 82861562636241 36418 && (cover leaf 165723125265851 splits3 82861562649865 36418 && (cover leaf 165723125265851 splits3 82861562640695 36418 && (cover leaf 165723125265851 splits3 82861562658773 36418 && (cover leaf 165723125265851 splits3 82861562658511 36418 && (cover leaf 165723125265851 splits3 82861562642529 36418 && (cover leaf 165723125265851 splits3 82861562642267 36418 && (cover leaf 165723125265851 splits3 82861562651175 36418 && (cover leaf 165723125265851 splits3 82861562657987 36418 && (cover leaf 165723125265851 splits3 82861562664799 36418 && (cover leaf 165723125265851 splits3 82861562642005 36418 && (cover leaf 165723125265851 splits3 82861562662441 36418 && (cover leaf 165723125265851 splits3 82861562668991 36418 && (cover leaf 165723125265851 splits3 82861562650651 36418 && (cover leaf 165723125265851 splits3 82861562661917 36418 && (cover leaf 165723125265851 splits3 82861562668729 36418 && (cover leaf 165723125265851 splits3 82861562664013 36418 && (cover leaf 165723125265851 splits3 82861562654843 36418 && (cover leaf 165723125265851 splits3 82861562645673 36418 && (cover leaf 165723125265851 splits3 82861562643315 36418 && (cover leaf 165723125265851 splits3 82861562656939 36418 && (cover leaf 165723125265851 splits3 82861562634145 36418 && true)))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard729, shard734, shard739, shard744, shard749, shard754, shard759, shard764, shard769, shard774, shard779, shard784, shard789, shard794, shard799, shard804, shard809, shard814, shard819, shard824, shard829, shard834, shard839, shard844⟩
#print axioms coverFrom115Prefix6
end Sieve
