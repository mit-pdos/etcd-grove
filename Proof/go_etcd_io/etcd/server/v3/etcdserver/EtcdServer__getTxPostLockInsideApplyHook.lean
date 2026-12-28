/-
Proof of `Spec/EtcdServer__getTxPostLockInsideApplyHook.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyThreadQ
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__getTxPostLockInsideApplyHook
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__ConsistentApplyingIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__UnsafeConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetConsistentIndex

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. A post-lock hook uses just the index move and the step that
starts the pending write, with the caller's lend half returned. -/
theorem EtcdServer.getTxPostLockInsideApplyHook.wp_proof_link
    (hA : consistentIndex.ConsistentApplyingIndex.spec (GF := GF) (hG := hG))
    (hU : consistentIndex.UnsafeConsistentIndex.spec (GF := GF) (hG := hG))
    (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (Lk : TLink GF) (γw : GName)
    (hMove : lkMoveK γ Lk iprop(True))
    (hHook : ∀ (st : ApplyState) (i : w64), st.pending = false →
      lendRead γw false ∗ consLk γ Lk st ⊢ |==> (lendRead γw false ∗ consLk γ Lk { st with k := i, pending := true })) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerCI s γ ci cl TRow.triv Lk }}
      (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"getTxPostLockInsideApplyHook"))
        (Val #()))
    {{ (g : GoFunc), RET #g; ⌜g ≠ func.nil⌝ ∗ hookSpec γ ci cl TM γw #g }} := by
  wp_start as #Hsrv
  wp_alloc_auto
  wp_pures
  wp_alloc sp as Hsp
  ipersist Hsp
  wp_auto
  iapply HΦ
  isplitr
  · ipureintro; simp [func.nil]
  iunfold hookSpec
  iintro %q %st %i %t %rt %b %bl %rtx %nm %rv %nz
  wp_start as ⟨HL, Hst, Happ, Hrt, Hbe, Hlh, %Hpre, #HP, %Hb, Hrd⟩
  obtain ⟨hp, hi, hlt, hce, hld⟩ := Hpre
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  iunfold isServerCI at Hsrv
  icases Hsrv with ⟨#Hfld, #Hci, #Hinv, -⟩
  wp_auto
  wp_apply hA ci i t $$ [$Happ] as Happ
  (try wp_auto)
  -- the batch lock's token, which the load's unlocked reads hold (`applyMeta`)
  iunfold batchLockInv at HL
  icases HL with ⟨%mm, Hmt, HTM, Htok, #Hreg⟩
  -- (D67 lead 8) with the lent read at the names' mode (`rdHeld`), which the unlocked read uses and gives back
  wp_apply_core (wp_ci_unsafeGetHook (Rw := TRow.triv) hU (srvCIP cl γ.reg γ.dn) q γ ci b rt st hp bl rtx nm rv nz Hb Lk hMove)
      $$ [Hst Hbe Hrt Htok Hrd] [HΦ Hmt HTM Happ Hlh applyingIdx applyingTerm]
  · iframe Hcipkg Hci Hinv Hst Hbe Hrt Htok Hrd
    -- (keepfix, route (i)) the state is loaded: no load of a non-zero index
    ileft; ipureintro; exact stLoaded_self_k0 γ st hld
  iintro ⟨Hst, Hbe, Hrt, Htok, Hrd⟩
  (try wp_auto)
  -- the applying index is above `ci`: set it
  wp_if_destruct
  · have hlst : (stLoaded γ st).pending = false ∧ i = (stLoaded γ st).p + 1 := by
      unfold stLoaded; split <;> exact ⟨hp, hi⟩
    wp_apply_core (wp_ci_hookSetQ (Rw := TRow.triv) hS (srvCIP cl γ.reg γ.dn) q γ ci (stLoaded γ st) i t rt hlst.1
        hlst.2 (by unfold stLoaded; split <;> exact hlt) Lk (lendRead γw false)
        (hHook (stLoaded γ st) i hlst.1)) $$ [Hst Htok Hrt Hlh] [HΦ Hmt HTM Happ Hbe Hrd]
    · iframe Hcipkg Hci Hinv Hst Htok Hrt Hlh
      -- (keepfix (c)) the applying triple's predicate, the caller's
      iright; imodintro; iapply (srvCIP_of_triple0 cl γ.reg γ.dn i t rt); iexact HP
    iintro Hst Hrt Hlh
    (try wp_auto)
    iapply HΦ
    iframe Happ Hbe Hrt Hlh Hrd
    isplitl [Hmt HTM]
    · iunfold hookDone; iexists mm; iframe; iexact Hreg
    have hw : { stLoaded γ st with k := i, pending := true } = { st with k := i, pending := true } := by
      unfold stLoaded; split <;> rfl
    rw [hw] at *
    iexact Hst
  · exfalso; exact Hif hce

theorem EtcdServer.getTxPostLockInsideApplyHook.wp_proof
    (hA : consistentIndex.ConsistentApplyingIndex.spec (GF := GF) (hG := hG))
    (hU : consistentIndex.UnsafeConsistentIndex.spec (GF := GF) (hG := hG))
    (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG)) :
    EtcdServer.getTxPostLockInsideApplyHook.spec (GF := GF) (hG := hG) := by
  intro s γ ci cl TM γr γw
  exact EtcdServer.getTxPostLockInsideApplyHook.wp_proof_link hA hU hS s γ ci cl TM (srvLink γr γw) γw
    (lkMoveK_srvLink γ γr γw) (fun st i _ => lkStepR_srvLink_hook γ γr γw st i)

end proof

end EtcdGrove
end Perennial
