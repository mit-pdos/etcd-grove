/-
What `RunNaming` takes and starts from: its share (`namingShare`), the naming workload's state from it (`nm_start`), the
client as naming's (`namingCli_of_new`), and the states behind the resolver's reports (`epSinces_out`).
Lean-first (no Rocq counterpart); #102 item 7.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingEnv
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingConn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingAU
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingFinal
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.WatchClientDist

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver naming
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

theorem nmTarget_size [GooseExts] : epSizeOk go!"nm/svc" ∧ epWatchSizeOk go!"nm/svc" := by
  refine ⟨nmSizeOk, fun rev => ?_⟩
  have h : (opWatchModel (epDir go!"nm/svc") (epWatchOps rev)).key = epDir go!"nm/svc" ∧
      (opWatchModel (epDir go!"nm/svc") (epWatchOps rev)).base.rangeEnd = prefixRangeEnd (epDir go!"nm/svc") := by
    constructor <;> simp [opWatchModel, opFold, withPrefixM, withRevM, OpFull.getInit, OpFull.newOp]
  unfold watchSizeOk
  rw [h.1, h.2]
  refine Nat.le_trans (m := 200) ?_ (by decide)
  decide +kernel

theorem resTarget_nm [GooseExts] (t : google_golang_org.grpc.resolver.Target) (h : t.URL'.Path' = go!"/nm/svc") :
    resTarget t = go!"nm/svc" := by
  unfold resTarget
  rw [h, if_neg (by decide)]
  decide

section share
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The naming workload's share at the endpoints `eps`**: the cluster, without authentication, and the prefix
`nm/svc/` of its KV, with nothing under it yet. -/
def namingShare [π : NetProtoGS] (eps : List GoString) : IProp GF :=
  iprop(∃ (Γ : DistView) (γr : ServerRaftNames) (γ γh : GName) (σ₀ : KVState),
    ⌜Γ.auth = false ∧ nmStart σ₀⌝ ∗ membersAt eps Γ ∗ kvInv γr Γ.kv ∗
    kvPfxHV Γ.kv nmDir γ nmChOk γh σ₀ ∗ monoListLbOwn γh ([] : List (List mvcc.Change)) ∗
    ghostVar γ (1 : Qp).half pfxV0)

end share

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The service's keys hold registrations** at every state of the KV's past. -/
theorem epLaw_of_pfx (γk : KVNames) (γ γh : GName) (σ₀ : KVState) (h0 : nmStart σ₀) (γr : ServerRaftNames) :
    ⊢ kvPfxHV (GF := GF) γk nmDir γ nmChOk γh σ₀ -∗ kvInv γr γk -∗ epLaw γk go!"nm/svc" := by
  iintro #Hpfx #Hkv
  iunfold epLaw
  iintro !> %σ #Hp
  imod (kvPfxV_past γk nmDir γ nmChOk γh σ₀ γr σ) $$ Hpfx Hkv Hp with ⟨-, %h⟩
  imodintro
  ipureintro
  rcases h.2 with hx | hx
  · exact epPast_of σ (hx.1.trans h0.1) (by rw [hx.2.1]; exact h0.2.1) h.1
  · exact epPast_of σ (hx.1.symm.trans h0.1) (by rw [← hx.2.1]; exact h0.2.1) h.1

/-- **The workload's state at the start**, from its half of the prefix. -/
theorem nm_start (γk : KVNames) (γ γh : GName) (σ₀ : KVState) (h0 : nmStart σ₀) (γr : ServerRaftNames) :
    ⊢ kvPfxHV (GF := GF) γk nmDir γ nmChOk γh σ₀ -∗ kvInv γr γk -∗ monoListLbOwn γh ([] : List (List mvcc.Change)) -∗
      ghostVar γ (1 : Qp).half pfxV0 ={⊤}=∗
      ∃ N, nmEnv N γr γk ∗ epLaw γk go!"nm/svc" ∗ epWatchAU γk ∗ nmSent N [] := by
  iintro #Hpfx #Hkv #Hl Hv
  imod nm_alloc γ $$ Hv with ⟨%N, #Hinv, Hs⟩
  iunfold nmInv at Hinv
  imod (epWatchAU_of_pfx γk nmDir γ nmChOk γh σ₀ γr "nm" (by decide) (nmW N)) $$ Hpfx Hkv Hinv with #HAU
  imodintro
  iexists N
  iframe HAU Hs
  isplitl []
  · iunfold nmEnv
    iexists γ, γh, σ₀
    iunfold nmInv
    iframe #
    ipureintro; exact h0
  · iapply epLaw_of_pfx γk γ γh σ₀ h0 γr $$ Hpfx Hkv

/-- `nm_now`, over the workload's state. -/
theorem nmEnv_now (N : NmNames) (γr : ServerRaftNames) (γk : KVNames) (L : List KVState) (ops : List (NmId × Bool)) :
    ⊢ nmEnv (GF := GF) N γr γk -∗ □ ([∗list] σ' ∈ L, client.kvPast γk σ') -∗ nmSent N ops ={⊤}=∗
      nmSent N ops ∗ ∃ σ is, ⌜NmNow ops σ is ∧ ∀ σ' ∈ L, KVExt σ' σ⌝ := by
  iintro #He #HL Hs
  iunfold nmEnv at He
  icases He with ⟨%γ, %γh, %σ₀, %h0, #Hkv, #Hpfx, #Hnm, -⟩
  iapply (nm_now N γk γ γh σ₀ h0 γr L ops) $$ Hpfx Hnm Hkv HL Hs

/-- **The states behind the reports `reps`**: each report is what a channel opened at one has received at another. -/
theorem epSinces_out (γk : KVNames) (reps : List NmRep) :
    □ ([∗list] r ∈ reps, epSince (GF := GF) γk go!"nm/svc" r.c r.ups) ⊢
      ∃ L : List KVState, □ ([∗list] σ ∈ L, client.kvPast γk σ) ∗
        ⌜∀ r ∈ reps, ∃ σa ∈ L, ∃ σb ∈ L, nmGot σa σb r.c r.ups⌝ := by
  induction reps with
  | nil =>
    iintro -
    iexists []
    isplitl []
    · iintro !>; iapply BigSepL.bigSepL_nil.2; itrivial
    · ipureintro; intro r h; simp at h
  | cons r reps ih =>
    iintro #H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨#H1, #H2⟩
    ihave ⟨%L, #HL, %hL⟩ := ih $$ [H2]
    · iintro !>; iexact H2
    iunfold epSince at H1
    icases H1 with ⟨%σa, #Ha, -, #H1⟩
    iunfold epSinceAt at H1
    icases H1 with ⟨%σb, #Hb, %hb⟩
    iexists σa :: σb :: L
    isplitl []
    · iintro !>
      iapply BigSepL.bigSepL_cons.2
      iframe Ha
      iapply BigSepL.bigSepL_cons.2
      iframe Hb HL
    · ipureintro
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨σa, by simp, σb, by simp, hb.2.1, hb.2.2.1, hb.2.2.2⟩
      · obtain ⟨a, ha, b, hb', h⟩ := hL x hx
        exact ⟨a, by simp [ha], b, by simp [hb'], h⟩

/-- What the recorder's reports say, apart from their addresses' slices. -/
theorem nmStates_since (γk : KVNames) (vs : List GoSlice) (reps : List NmRep) :
    ([∗list] v;r ∈ vs;reps, v ↦*□ r.addrs ∗ epSince (GF := GF) γk go!"nm/svc" r.c r.ups) ⊢
      [∗list] r ∈ reps, epSince γk go!"nm/svc" r.c r.ups := by
  refine Entails.trans ?_ (Entails.trans (BigSepL2.bigSepL2_const_sepL_right (l1 := vs)
    (Φ := fun _ (r : NmRep) => epSince (GF := GF) γk go!"nm/svc" r.c r.ups)).1 and_elim_r)
  apply BigSepL2.bigSepL2_mono
  intro k v r _ _
  iintro ⟨-, H⟩; iexact H

/-- The states the `List`s were read at, and the maps they returned. -/
theorem nmLists_split (sl : GoSlice) (γk : KVNames) :
    nmLists (GF := GF) sl γk ⊢ ∃ (ms : List Loc) (σs : List KVState), sl ↦* ms ∗
      □ ([∗list] σ ∈ σs, client.kvPast γk σ) ∗ ⌜∀ σ ∈ σs, nmAddUp .last ∉ (nmUps nmDir σ).flatten⌝ ∗
      [∗list] m;σ ∈ ms;σs, m ↦$ epMap (epKvs go!"nm/svc" σ.kvs) := by
  unfold nmLists
  iintro ⟨%ms, %σs, Hsl, -, H⟩
  iexists ms, σs
  iframe Hsl
  ihave H := BigSepL2.bigSepL2_sep_eqv.1 $$ H
  icases H with ⟨#Hp, H⟩
  ihave H := BigSepL2.bigSepL2_sep_eqv.1 $$ H
  icases H with ⟨#Hl, H⟩
  iframe H
  isplitl []
  · iintro !>
    ihave ⟨-, #H⟩ := (BigSepL2.bigSepL2_const_sepL_right (l1 := ms)
      (Φ := fun _ (σ : KVState) => client.kvPast (GF := GF) γk σ)).1 $$ Hp
    iexact H
  · ihave ⟨-, #H⟩ := (BigSepL2.bigSepL2_const_sepL_right (l1 := ms)
      (Φ := fun _ (σ : KVState) => iprop(⌜nmAddUp .last ∉ (nmUps nmDir σ).flatten⌝ : IProp GF))).1 $$ Hl
    iintro %σ %hσ
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hσ
    ihave %h := BigSepL.bigSepL_lookup hi $$ H
    ipureintro; exact h

end laws

section cli
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- A new client is not nil and has its logger. -/
theorem isNewClient_logger (cl : Loc) (eps : List GoString) (V : WEnv GF) :
    isNewClient cl eps V ⊢ ⌜cl ≠ null⌝ ∗ isClientLogger cl := by
  iintro #H
  iunfold isNewClient at H
  icases H with ⟨-, #H, -⟩
  iunfold retryClientOk at H
  icases H with ⟨%h, #Hl, -⟩
  iframe Hl
  ipureintro; exact h

end cli

end etcd_dist_client
end EtcdGrove
end Perennial

end
