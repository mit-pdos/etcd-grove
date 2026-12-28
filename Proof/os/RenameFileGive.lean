/-
**`os.Rename` of a file whose source name code gives away at the commit** (2026-12-28). `os.Rename.fileSnc_core`
(`Proof/os/RenameFileCore.lean`) keeps a share of the source's claim in code across the call, so the name cannot be
written again before the call returns. A snapshot directory's owner needs more: once the rename took effect, another
save may link a new file at the source's name while this call is still returning. Here the caller's update holds the
whole claim on the source, and code only the knowledge that the log is past the claim's history (`osLogLb h.next`),
taken before the call. That nothing writes the source name between that moment and the commit is not assumed: the
update still has the whole claim, at the same history `h`, when the rename commits.

Under `FsNoErrOn`: a call that failed after its effect would retry (`EINTR`), and the retry could move a file someone
else linked meanwhile. Without I/O errors the first call succeeds. Lean-first.
-/
module

public import Proof.os.RenameFileCore
@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- See the file header. `q2`, `r2`: code's and the update's shares of the destination's claim. -/
theorem os.Rename.fileGive_core (d bs d' bt : GoString) (j j' i : Ino) (N N' : NameSet) (R : Roots) (dq dq' : DFrac)
    (h h' : NamesH) (q2 r2 qc : Qp) (Q : Option (Nat × Nat) → IProp GF)
    (hbs : NameOk bs) (hbt : NameOk bt) (hN : N.Mem bs) (hN' : N'.Mem bt) (hkey : (j, N) ≠ (j', N'))
    (hsrc : h.cur !! bs = some (.file i)) (htgt : ∀ J, h'.cur !! bt ≠ some (.dir J)) (hq2 : q2 + r2 = 1)
    (hsr : SameRootR R (child d bs) (child d' bt))
    (hno : FsNoErrOn (· = child d' bt)) (hf1 : PathFits (child d bs)) (hf2 : PathFits (child d' bt)) :
    {{ osInv ∗ osSharedInv R ∗ osPathS R d dq j ∗ osPathS R d' dq' j' ∗ osCallPerm (callKey R d) qc ∗
        osLogLb h.next ∗ osNames j' N' (DFrac.own q2) h' ∗
        osAUnc iprop(osNames j N (DFrac.own 1) h ∗ osNames j' N' (DFrac.own r2) h')
          (renFileOut j j' i N N' bs bt h h' (DFrac.own 1) (DFrac.own r2)) Q }}
      (App (App (Val (@! _root_.Perennial.os.Rename)) (Val #(child d bs))) (Val #(child d' bt)))
    {{ RET #GoInterface.nil; osPathS R d dq j ∗ osPathS R d' dq' j' ∗ osCallPerm (callKey R d) qc ∗
        ∃ xs : Nat × Nat, Q (some xs) ∗ logOut (max h.next h'.next) (renFileEnt j bs j' bt i h') (some xs) ∗
          claimOut j' N' (DFrac.own q2) h' (renFileEnt j bs j' bt i h') (<[bt := .file i]> h'.cur) (some xs) }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hp', Hperm, #Hlb1, Hn2, Hau⟩
  imod osNames_next R j' N' _ h' CoPset.subseteq_top $$ Hsi Hn2 with ⟨Hn2, #Hlb2⟩
  ihave #Hlb := osLogLb_max h.next h'.next $$ [Hlb1 Hlb2]
  · iframe #
  iclear Hlb1 Hlb2
  imod osSharedInv_rootsOk R CoPset.subseteq_top $$ Hsi with %hRo
  icases osPathS_callKey R d _ _ $$ Hp with ⟨Hp, %hkd⟩
  icases osPathS_callKey R d' _ _ $$ Hp' with ⟨Hp', %hkd'⟩
  have hk : callKey R (child d' bt) = callKey R d := by
    rw [callKey_of_sameRoot hRo hsr, hkd]
  ihave Hperm := osCallPerm_congr qc hk.symm $$ Hperm
  try wp_auto
  wp_stub os.fsLstatDir.impl
  wp_apply wp_osCallBeginS R _ qc (max h.next h'.next) CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  wp_apply wp_osLstatDirS_mem R d' bt j' N' dq' (DFrac.own q2) h' t s0 qc hbt hN'
    CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hp' Hn2 Hk as %isDir %e %hd Hperm Hp' Hn2
  ihave Hperm := osCallPerm_congr qc ((hkd' bt).symm.trans hk) $$ Hperm
  have hd1 : isDir ≠ 1 := fun h1 => by obtain ⟨⟨J, hJ⟩, -⟩ := hd h1; exact htgt J hJ
  (try rw [decide_eq_false (show isDir ≠ W64 1 from hd1)])
  try wp_auto
  wp_for_bind
  wp_for_step
  icases osCallPerm_child R d bs _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  wp_stub os.fsRename.impl
  wp_apply +noauto wp_osCallBeginS R _ qc (max h.next h'.next) CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  wp_apply +noauto (wp_aunc_step "Rename" _
    iprop(osNames j N (DFrac.own 1) h ∗ osNames j' N' (DFrac.own r2) h')
    (renFileOut j j' i N N' bs bt h h' (DFrac.own 1) (DFrac.own r2)) Q) $$ Hau [-]
  iintro ⟨Hw1, Hr2⟩
  ihave Hw2 := (osNames_join j' N' q2 r2 h' hq2).1 $$ [Hn2 Hr2]
  · iframe
  iapply wp_osRenameFileSW R d bs d' bt j j' i N N' dq dq' h h' t s0 qc hbs hbt hN hN' hkey hsrc
    htgt (Nat.le_trans (Nat.le_max_left _ _) hs) (Nat.le_trans (Nat.le_max_right _ _) hs) hsr
    osN_sub_au osShN_sub_au $$ Hos Hsi Hp Hp' Hw1 Hw2 Hk
  iintro %e Hperm Hp Hp' Hres %hne
  -- no I/O error: the first call succeeds
  have he0 : e = W64 0 := Classical.byContradiction fun hc => hne hc ⟨hno, hf1, hf2⟩
  subst he0
  icases Hres with (⟨%he, -, -⟩ | ⟨%x, Hlog, Hw1, Hw2⟩)
  · exact absurd rfl he
  icases (osNames_join j' N' q2 r2 _ hq2).2 $$ Hw2 with ⟨Hn2, Hr2⟩
  unfold osLogged
  icases Hlog with ⟨%hst, #He, #Hl⟩
  iright
  iexists some (x, s0)
  isplitl [Hw1 Hr2]
  · dsimp only [renFileOut, logOut, claimOut, osLogged, renFileEnt]; iframe; iframe #
    ipureintro; exact ⟨hs, hst⟩
  iintro HQ
  try wp_auto
  wp_for_post
  iapply HΦ
  iframe Hp Hp' Hperm
  iexists (x, s0)
  iframe HQ
  dsimp only [logOut, claimOut, osLogged, renFileEnt]; iframe; iframe #
  ipureintro; exact ⟨hs, hst⟩

end proof

end EtcdGrove
end Perennial
