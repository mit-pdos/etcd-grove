/-
**The naming workload's reads of its prefix** (#102 item 7, 2026-12-22): what the owner of a prefix of the shared KV
(`kvPfxHV`) gives the endpoint manager and the resolver. A past state of the KV is one whose changes the owner has a
lower bound of (`kvPfxV_pastNow`, `kvPfxV_pastOf`), so the owner can supply the watch's read update
(`epWatchAU_of_pfx`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVPfxHV
public import Proof.go_etcd_io.etcd.client.v3.KVPast
public import Proof.go_etcd_io.etcd.client.v3.naming.EpDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver naming
open etcd_dist

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **A prefix's owner can supply the endpoint watch's read update.** -/
theorem epWatchAU_of_pfx (γk : KVNames) (p : GoString) (γ : GName) (okp : mvcc.Change → Prop) (γh : GName)
    (σ₀ : KVState) (γr : ServerRaftNames) (s : String) (hs : s ≠ "share")
    (W : PfxV → IProp GF) [hW : ∀ v, Timeless (W v)] :
    ⊢ kvPfxHV (GF := GF) γk p γ okp γh σ₀ -∗ kvInv γr γk -∗
      inv (client.kvClientN .@ s) iprop(∃ v, ghostVar γ (1 : Qp).half v ∗ W v) ={⊤}=∗ epWatchAU γk := by
  iintro #Hpfx #Hkv #Hinv
  imod (kvPfxV_pastNow γk p γ okp γh σ₀ γr) $$ Hpfx Hkv with ⟨%σa, #Hla, #Hpa, %ha⟩
  imodintro
  iunfold epWatchAU
  iexists (fun σ => iprop(monoListLbOwn γh σ.changes ∗ ⌜KVExt σ₀ σ ∧ σa.changes <+: σ.changes⌝))
  isplitl
  · ihave #Hau := (kvPfxV_readAuH γk p γ okp γh σ₀ s hs W
      σa.changes (fun σ => iprop(monoListLbOwn γh σ.changes ∗ ⌜KVExt σ₀ σ ∧ σa.changes <+: σ.changes⌝))) $$ []
    · iframe Hpfx Hinv Hla
      iintro !> %σ %hσ Hh HW
      ihave #Hl := monoListLbOwn_get γh 1 σ.changes $$ Hh
      imodintro
      iframe Hh HW
      iintro !>
      iframe Hl
      ipureintro; exact ⟨hσ.2.1, hσ.1⟩
    iexact Hau
  · iintro !> %σ ⟨#Hl, %hσ⟩
    iapply (kvPfxV_pastOf γk p γ okp γh σ₀ γr σa σ ha hσ.1 hσ.2) $$ Hpfx Hkv Hpa Hl

end etcd_dist_client
end EtcdGrove
end Perennial

end
