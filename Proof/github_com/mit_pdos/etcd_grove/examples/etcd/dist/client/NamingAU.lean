/-
**The naming workload's reads of its prefix** (#102 item 7, 2026-12-22): what the owner of a prefix of the shared KV
(`kvPfxHP`) gives the endpoint manager and the resolver. A past state of the KV is one whose changes the owner has a
lower bound of (`kvPfxP_pastNow`, `kvPfxP_pastOf`), so the owner can supply the watch's read update
(`epWatchAU_of_pfx`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVPfxHist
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

theorem kvN_share_mask : (↑kvN : CoPset) ⊆ ⊤ \ ↑kvShareN := by
  intro x hx
  rw [Std.LawfulSet.mem_diff]
  refine ⟨CoPset.mem_full, fun h => ?_⟩
  have h2 := client.kvClientN_mask x (nclose_subseteq client.kvClientN "share" x h)
  rw [Std.LawfulSet.mem_diff] at h2
  exact h2.2 hx

/-- **The shared KV's state now**: one of the past, its changes a lower bound of the shared history. -/
theorem kvPfxP_pastNow (γk : KVNames) (p : GoString) (γ : GName) (okp : mvcc.Change → Prop) (γh : GName)
    (σ₀ : KVState) (γr : ServerRaftNames) :
    ⊢ kvPfxHP (GF := GF) γk p γ okp γh σ₀ -∗ kvInv γr γk ={⊤}=∗
      ∃ σ, monoListLbOwn γh σ.changes ∗ client.kvPast γk σ ∗ ⌜KVExt σ₀ σ⌝ := by
  iintro #Hpfx #Hkv
  iunfold kvPfxHP at Hpfx
  icases Hpfx with ⟨%ps, %i, %ok, -, #Hsh⟩
  iunfold kvPfxInvP at Hsh
  iinv Hsh with >Hs Hcloses
  icases Hs with ⟨%σ, Hσ, Hviews, Hh, Hrc, %Hσok⟩
  imod (client.kvPast_now γr γk (⊤ \ ↑kvShareN) kvN_share_mask σ) $$ Hkv Hσ with ⟨Hσ, #Hp⟩
  ihave #Hl := monoListLbOwn_get γh 1 σ.changes $$ Hh
  imod Hcloses $$ [Hσ Hviews Hh Hrc] with -
  · inext; iexists σ; iframe Hσ Hviews Hh Hrc; ipureintro; exact Hσok
  imodintro
  iexists σ
  iframe Hl Hp
  ipureintro; exact Hσok.1

/-- **An extension of the start whose changes are a lower bound of the history, beyond those of a past state, is a
past state.** -/
theorem kvPfxP_pastOf (γk : KVNames) (p : GoString) (γ : GName) (okp : mvcc.Change → Prop) (γh : GName)
    (σ₀ : KVState) (γr : ServerRaftNames) (σa σ : KVState) (ha : KVExt σ₀ σa) (hσ : KVExt σ₀ σ)
    (hp : σa.changes <+: σ.changes) :
    ⊢ kvPfxHP (GF := GF) γk p γ okp γh σ₀ -∗ kvInv γr γk -∗ client.kvPast γk σa -∗
      monoListLbOwn γh σ.changes ={⊤}=∗ client.kvPast γk σ := by
  iintro #Hpfx #Hkv #Hpa #Hl
  iunfold kvPfxHP at Hpfx
  icases Hpfx with ⟨%ps, %i, %ok, -, #Hsh⟩
  iunfold kvPfxInvP at Hsh
  iinv Hsh with >Hs Hcloses
  icases Hs with ⟨%σ', Hσ, Hviews, Hh, Hrc, %Hσok⟩
  ihave %Hpre := mono_list_auth_lb_valid (GF := GF) γh 1 σ'.changes σ.changes $$ Hh Hl
  imod (client.kvPast_between γr γk (⊤ \ ↑kvShareN) kvN_share_mask σa σ σ' (hσ.1.trans ha.1.symm) hp
    (hσ.2.1.trans Hσok.1.2.1.symm) Hpre.2) $$ Hkv Hpa Hσ with ⟨Hσ, #Hp⟩
  imod Hcloses $$ [Hσ Hviews Hh Hrc] with -
  · inext; iexists σ'; iframe Hσ Hviews Hh Hrc; ipureintro; exact Hσok
  imodintro
  iexact Hp

/-- **A prefix's owner can supply the endpoint watch's read update.** -/
theorem epWatchAU_of_pfx (γk : KVNames) (p : GoString) (γ : GName) (okp : mvcc.Change → Prop) (γh : GName)
    (σ₀ : KVState) (γr : ServerRaftNames) (s : String) (hs : s ≠ "share")
    (W : PfxV → IProp GF) [hW : ∀ v, Timeless (W v)] :
    ⊢ kvPfxHP (GF := GF) γk p γ okp γh σ₀ -∗ kvInv γr γk -∗
      inv (client.kvClientN .@ s) iprop(∃ v, ghostVar γ (1 : Qp).half v ∗ W v) ={⊤}=∗ epWatchAU γk := by
  iintro #Hpfx #Hkv #Hinv
  imod (kvPfxP_pastNow γk p γ okp γh σ₀ γr) $$ Hpfx Hkv with ⟨%σa, #Hla, #Hpa, %ha⟩
  imodintro
  iunfold epWatchAU
  iexists (fun σ => iprop(monoListLbOwn γh σ.changes ∗ ⌜KVExt σ₀ σ ∧ σa.changes <+: σ.changes⌝))
  isplitl
  · ihave #Hau := (kvPfxP_readAuHE ((⊤ \ ↑srvRaftN) \ ↑kvN) client.kvClientN_mask γk p γ okp γh σ₀ s hs W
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
    iapply (kvPfxP_pastOf γk p γ okp γh σ₀ γr σa σ ha hσ.1 hσ.2) $$ Hpfx Hkv Hpa Hl

end etcd_dist_client
end EtcdGrove
end Perennial

end
