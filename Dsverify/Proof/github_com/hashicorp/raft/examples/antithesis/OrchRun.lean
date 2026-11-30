/- Lean-first (no Rocq counterpart).

#68 H2b: `antithesis.OrchRun`'s proof: `WellFormed(d)` (false: return), `Register()` (the deployment's
codec), the restricted admin on a goroutine of its own (`admin`, from the share's `adminShare` with the
receipts and credits of two counted steps: the kit's `adminCtxT`, the draw made if no machine has made it,
`DrawDefs.lean`), the warm-up sleep, then remote's `Check` (`hraftnet.RemoteCheck`).
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.OrchRun
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.WellFormed
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.Register
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.admin
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.RemoteCheck
public import Perennial.Proof.time.Link

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.antithesis

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.hashicorp.raft.examples.hraftnet (HK)

attribute [local instance] GooseGlobalGS.gooseInvGS

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]
variable [π : Net.NetProtoGS] [rsem : github_com.hashicorp.raft.Assumptions]
variable [ρ : github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS] [hRB : ReceiptBoundLe GF (2 ^ 62)]
variable [NaInvG GF]
variable [net.rpc.Assumptions]

set_option goose.wp.extras true

theorem OrchRun.wp_proof (wp_WellFormed : WellFormed.spec (GF := GF))
    (wp_Register : Register.spec (GF := GF))
    (wp_admin : admin.spec (GF := GF))
    (wp_RemoteCheck : hraftnet.RemoteCheck.spec (GF := GF)) :
    OrchRun.spec (GF := GF) := by
  intro v D ops warmMs adminMs hops1 hops2 hms
  have hrb := hRB.receiptBound_le
  rcases D with ⟨kit, coll, pv⟩
  wp_start as ⟨#Hmu, Hcu, #Hd, Hsh⟩
  wp_auto
  wp_apply (wp_WellFormed v ⟨kit, coll, pv⟩) $$ []
  · iframe #
  by_cases hwf : hraft_ant.wellFormed ⟨kit, coll, pv⟩
  rotate_left
  · rw [decide_eq_false hwf]
    wp_auto
    iapply HΦ; itrivial
  rw [decide_eq_true hwf]
  (try wp_auto)
  ispecialize Hsh $$ %hwf
  icases Hsh with ⟨%K, %γp, %hK, Hsh⟩
  simp only at hK
  subst hK
  have hD := K.hD
  iunfold orchShare at Hsh
  icases Hsh with ⟨Has, #Hrem, #Hmap, #Hpend, Hlib, Hbud⟩
  ihave #Hk := Hd
  iunfold hraft_ant.deployRepr at Hk
  icases Hk with ⟨#Hkit, -⟩
  wp_apply +noauto wp_Register $$ [Hcu] as #Hcod
  · iframe #; iexact Hcu
  -- (helper sv) two counted steps' receipts and credits, for the admin's claim on the draw
  wp_pure
  wp_pure
  wp_pure
  wp_pure
  wp_bind (App (Val (GoInstruction (StructFieldRef _ _))) (Val _))
  iapply wp_go_step_receipt'
  case hv => exact isPanic_intoVal _
  inext
  iintro Hr1 Hlc1
  iapply wp_value'
  wp_load
  wp_pure
  wp_pure
  wp_load
  wp_pure
  wp_pure
  wp_bind (App (Val (GoInstruction (FuncResolve _ _))) (Val _))
  iapply wp_go_step_receipt'
  case hv => exact isPanic_intoVal _
  inext
  iintro Hr2 Hlc2
  iapply wp_value'
  iapply fupd_wp
  imod adminShare_ctx K $$ [Hlc1 Hlc2 Hr1 Hr2 Has] with #Hac
  · iframe Hlc1 Hlc2 Has
    iapply (receipt_add 1 1).2
    iframe Hr1 Hr2
  imodintro
  (try wp_auto)
  wp_apply wp_fork $$ []
  · wp_apply (wp_admin K v.Kit' adminMs hms) $$ [] as %hF
    · iframe #; ipureintro; omega
    exact hF.elim
  (try wp_auto)
  wp_apply time.wp_Sleep
  (try wp_auto)
  wp_apply (wp_RemoteCheck K.g.st γp v.Kit' K.D ops hops1 hops2 hD.nc_pos hD.nc_le (by omega))
    $$ [Hlib Hbud]
  · iframe #; iframe Hlib Hbud
  (try wp_auto)
  iapply HΦ
  itrivial

end proof

end github_com.hashicorp.raft.examples.antithesis

end Perennial
