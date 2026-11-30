/- Lean-first (no Rocq counterpart).

# The store orchestrator's contract at the start (k8s-dist K12b-22, S8)

`storeContract_alloc`: what the start hands the store orchestrator as `storeOrchShare`'s wand. The seed posts
are `seedQK` (`seedAU`'s, the seed's flag selected by its key); after both seeds, `seedInv_end` gives regP's
owner half at the seeded state, `kInvD_alloc` the store's invariant at `g0 := seedSharedL r1 r2`, `pendD_alloc`
the pending context and lintest's initial state, and `storeDoOk_of_StoreCodecLate` the codec's contract at the
late values `⟨γ, γl, γp, g0⟩` (D1 of `notes/k8s-dist-k12-scope.md`, "K12 S1"), under `StoreCodec.spec` (the
callee's spec, a hypothesis: the linking module passes `NodeLinked`'s) and the package fact (`storeContract`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreStart
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreNodeShares
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.PendD

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode k8s k8s_etcd3 Net
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output)
open go_etcd_io.etcd.server.v3.etcdserver etcd_dist

/-- mvcc's two `Pos.Countable Change` instances (`InvIndex`'s and the API's, the same encoding) agree:
`SeedPhase`'s ghost state is elaborated at the first, `StoreStart`'s at the second. -/
theorem change_countable_eq [GooseExts] :
    (mvcc.Change.countable : Pos.Countable mvcc.Change) = mvcc.api.change_api_countable := rfl

section start
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [github_com.mit_pdos.etcd_grove.examples.lib.remote.Assumptions]
variable [github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]

/-- **The seed posts** (`storeOrchShare`'s `Q`): the seed invariant's token half and `seedQ` at the key's flag
(`γA` for `kA`, `γB` otherwise). -/
def seedQK (γc γA γB γsh : GName) (σ₀ : KVState) (k : GoString) (σ : KVState) : IProp GF :=
  iprop(ghostVar γc (1 : Qp).half () ∗ seedQ (if k = kA then γA else γB) γsh (kvOpStep (seedOp k)) σ₀ σ)

theorem seedQK_A (γc γA γB γsh : GName) (σ₀ σ : KVState) :
    seedQK (GF := GF) γc γA γB γsh σ₀ kA σ =
      iprop(ghostVar γc (1 : Qp).half () ∗ seedQ γA γsh (kvOpStep (seedOp kA)) σ₀ σ) := by
  simp [seedQK]

theorem seedQK_B (γc γA γB γsh : GName) (σ₀ σ : KVState) :
    seedQK (GF := GF) γc γA γB γsh σ₀ kB σ =
      iprop(ghostVar γc (1 : Qp).half () ∗ seedQ γB γsh (kvOpStep (seedOp kB)) σ₀ σ) := by
  have h : (kB = kA) = False := by simp only [eq_iff_iff, iff_false]; decide
  simp only [seedQK, h, if_false]

variable [π : NetProtoGS] [ρ : RemoteGS]

/-- **The store orchestrator's contract** (`storeOrchShare`'s wand) from the seed invariant, the store's history
at the boot state `σ₀`, the remote library's context and the store addresses' late service. -/
theorem storeContract_alloc
    (wp_Do : Do.spec_svc (GF := GF) (hG := hG) (I := Input) (O := SOut))
    (wp_StoreCodec : StoreCodec.spec (GF := GF) (hG := hG))
    (c : StoreCfg GF DObj) (hcd : CfgD c) (γs γsh γc γA γB : GName) (N : Namespace) (σ₀ : KVState)
    (hk : σ₀.kvs = []) (hch : σ₀.changes = [[]]) (hc0 : σ₀.compacted = 0)
    (hb : 1 + receiptBound GF ≤ 2 ^ 61) (addrsL : List GoString) (Hbud : ∀ a ∈ addrsL, ρ.bud a = none) :
    inv N (seedInvBody γs γc (seedW γA γB γsh (kvOpStep (seedOp kA)) (kvOpStep (seedOp kB)) regP σ₀)) ∗
      shistOwn c σ₀ ∗ mapCtx (Gg := hG.goose_globalGS) (I := Input) ∗
      ([∗list] a ∈ addrsL, svcAddr (Gg := hG.goose_globalGS) (storeSvcLate c γs γsh σ₀).toRSvc a) ⊢
    storeContract c (seedQK γc γA γB γsh σ₀) pendDE addrsL
      (isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist) := by
  have hrev0 : σ₀.rev = 1 := by unfold KVState.rev; rw [hc0, hch]; rfl
  iintro ⟨#Hinv, Hsh, #Hm, #Has⟩
  iunfold storeContract
  iintro %r1 %r2 %σ1 %σ2
  rw [seedQK_A, seedQK_B]
  iintro HA HB %Hr
  obtain ⟨hr1, hr2, h1r, h12r⟩ := Hr
  icases HA with ⟨Hc1, HqA⟩
  icases HB with ⟨Hc2, HqB⟩
  iunfold seedQ at HqA HqB
  icases HqA with ⟨HgA, -, %HfA⟩
  icases HqB with ⟨HgB, #HlbB, %HfB⟩
  obtain ⟨hextA, -, -⟩ := HfA
  obtain ⟨hextB, -, hrevB⟩ := HfB
  have hle := hextB.rev_le
  have h12 : σ1.rev < σ2.rev := by omega
  imod (seedInv_end ⊤ N (by simp) γs γc γA γB γsh (kvOpStep (seedOp kA))
    (kvOpStep (seedOp kB)) regP σ₀ σ1 σ2 h12 (seedOp_changes_prefix kB σ2))
    $$ [Hinv Hc1 Hc2 HgA HgB] with ⟨Hs, %Hend⟩
  · iframe Hinv Hc1 Hc2 HgA HgB
  obtain ⟨e1, hp, e2⟩ := Hend
  have hr : (kvOpStep (seedOp kB) σ2).rev + 1 < 2 ^ 63 := by
    have := seedOp_rev_le kB σ2; omega
  imod (kInvD_alloc c hcd γs γsh ⊤ hk hch hc0 hextA hextB e1 hp e2 r1 r2 hr1 hr2 hr hb)
    $$ [Hs HlbB Hsh] with ⟨%γ, #HkI, Hst⟩
  · rw [← change_countable_eq]
    iframe Hs HlbB Hsh
  obtain ⟨hwf, -, hrv, -, -⟩ := seedSharedL_ok r1 r2 h1r h12r
  have hnw : NoWrap (⟨seedSharedL r1 r2, []⟩ : GCfg) := by
    unfold NoWrap; simp only; rw [hrv]; omega
  imod (pendD_alloc γ (seedSharedL r1 r2) hnw ⊤) $$ Hst with ⟨%γl, %γp, #Hpc, Hlib⟩
  ihave #Hl : lateOk c γs γsh σ₀ ⟨γ, γl, γp, seedSharedL r1 r2⟩ $$ []
  · iunfold lateOk
    iframe HkI Hpc
    ipureintro; simp only; rw [hwf.1]; exact Nat.le_refl _
  imodintro
  isplitr
  · ipureintro; unfold storeRevBound; omega
  iexists pendDLib γl (seedSharedL r1 r2)
  rw [show (pMF (seedSharedL r1 r2) decOp).init = fInit (seedSharedL r1 r2) from rfl]
  iframe Hlib
  imodintro
  iintro %Φ #Pd HΦ
  ihave #Prem : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote $$ []
  · iPkgInit
  iapply (storeDoOk_of_StoreCodecLate wp_Do wp_StoreCodec c γs γsh σ₀ ⟨γ, γl, γp, seedSharedL r1 r2⟩ addrsL
    Hbud) $$ [] HΦ
  iframe Pd Prem Hm Has Hl

end start

end k8s_dist
end EtcdGrove
end Perennial
