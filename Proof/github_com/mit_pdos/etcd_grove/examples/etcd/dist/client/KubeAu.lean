/- Lean-first (no Rocq counterpart).

# The kube workload's updates of the shared KV (#102 item 15, 2026-12-24)

The invariant `kubeInv` (`KubeWorkDefs.lean`) beside the shared KV (`kubeKV`), and what each request's update does to it:
- `kubeReadAu`: a read learns `kubeSaw`: the state is one of the history, after the states read before it, and its
  counters' sum is the log's;
- `kubePutAu`, `kubeDelAu`: the increment and the delete of a counter read at `σg` (`kubeSaw`), each with its request's
  token: on the counter unchanged since (`kube_same`) it logs the request, else it gives the token back; both states,
  before and after, are of the history, for the `Get`s at the two revisions;
- `kube_newer`: a refused request finds the counter absent or changed after the revision read.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KubeWorkDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist
open mvcc (findKey)

section pure
variable [GooseExts]

/-- A counter as the workload writes it: absent, or a positive number (what `kubeValue` checks). -/
def kubeCnt (o : Option EtcdKv) : Prop := ∀ v, o = some v → ∃ m : Nat, 0 < m ∧ m < 2 ^ 63 ∧ v.value = kubeStr m

/-- What is known of a counter read: absent, or a positive number, at most the sum. -/
def kubeOpt (o : Option EtcdKv) : Prop := ∀ v, o = some v → ∃ m : Nat, 0 < m ∧ m ≤ 160 ∧ v.value = kubeStr m

/-- The number read, `0` if absent. -/
def kubeN (o : Option EtcdKv) : Nat := ((o.map fun v => kubeNum v.value).getD 0).toNat

theorem kubeN_some {v : EtcdKv} {m : Nat} (hm : m < 2 ^ 63) (hv : v.value = kubeStr m) : kubeN (some v) = m := by
  simp [kubeN, hv, kubeNum_str m hm]

theorem kubeOpt.cnt {o : Option EtcdKv} (h : kubeOpt o) : kubeCnt o := by
  intro v hv
  obtain ⟨m, h1, h2, h3⟩ := h v hv
  exact ⟨m, h1, by omega, h3⟩

theorem kubeCnt.lt {o : Option EtcdKv} (h : kubeCnt o) : kubeN o < 2 ^ 63 := by
  cases o with
  | none => simp [kubeN]
  | some v => obtain ⟨m, -, h2, h3⟩ := h v rfl; rw [kubeN_some h2 h3]; exact h2

theorem kubeCnt.pos {v : EtcdKv} (h : kubeCnt (some v)) : 0 < kubeN (some v) := by
  obtain ⟨m, h1, h2, h3⟩ := h v rfl; rw [kubeN_some h2 h3]; exact h1

theorem kubeN_le {o : Option EtcdKv} (h : kubeOpt o) : kubeN o ≤ 160 := by
  cases o with
  | none => simp [kubeN]
  | some v => obtain ⟨m, -, h2, h3⟩ := h v rfl; rw [kubeN_some (by omega) h3]; exact h2

theorem kubeAtKey_eq {k : GoString} {s : List EtcdKv} (h : kubeOpt (findKey k s)) :
    kubeAtKey k s = kubeN (findKey k s) := by
  unfold kubeAtKey
  cases hf : findKey k s with
  | none => simp [kubeN]
  | some v =>
    obtain ⟨m, -, h2, h3⟩ := h v hf
    rw [kubeN_some (by omega) h3]
    simp [h3, kubeNum_str m (by omega)]

/-- The counters of a state read are small positive numbers. -/
theorem KubeSt.opt {es : List KReq} {F : List Nat} {σ : KVState} (h : KubeSt es F (pfxView kubePfx σ))
    (hs : logSum (dOf es) F ≤ 160) (k : GoString) (hk : kubePfx <+: k) : kubeOpt (findKey k σ.kvs) := by
  intro v hv
  have hmem : v ∈ pfxView kubePfx σ := mem_pfxView_of (mvcc.findKey_mem hv) (by rw [mvcc.findKey_key hv]; exact hk)
  obtain ⟨-, m, h1, h2, h3⟩ := h.2 v hmem
  have hle := (h.num_le v hmem).2
  rw [h3, kubeNum_str m h2] at hle
  exact ⟨m, h1, by omega, h3⟩

/-- **A counter at the mod revision read is the counter read.** -/
theorem kube_same {σ₀ σg σ : KVState} (h0 : σ₀.kvs = []) (hg : KVExt σ₀ σg) (h : KVExt σ₀ σ)
    (hp : σg.changes <+: σ.changes) (hr : kvRoom σ) (k : GoString) (hm : modOf k σ.kvs = modOf k σg.kvs) :
    findKey k σ.kvs = findKey k σg.kvs := by
  rcases findKey_later hg h hp k with e | e
  · exact e
  · cases hf : findKey k σ.kvs with
    | none =>
      cases hf' : findKey k σg.kvs with
      | none => rfl
      | some w =>
        exfalso
        obtain ⟨r, h1, h2, h3⟩ := findKey_rev h0 hg k w hf'
        have hle : σg.rev ≤ σ.rev := by
          have := hp.length_le; rw [hg.rev_eq, h.rev_eq]; omega
        simp only [modOf, hf, hf', Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, h3] at hm
        unfold kvRoom at hr
        word
    | some v =>
      exfalso
      obtain ⟨r, h1, h2, h3⟩ := e v hf
      unfold kvRoom at hr
      cases hf' : findKey k σg.kvs with
      | none =>
        simp only [modOf, hf, hf', Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, h3] at hm
        word
      | some w =>
        obtain ⟨r', h1', h2', h3'⟩ := findKey_rev h0 hg k w hf'
        simp only [modOf, hf, hf', Option.map_some, Option.getD_some, h3, h3'] at hm
        word

/-- **A counter at another mod revision than the one read** is absent, or was changed after it (`kubeRefused`). -/
theorem kube_newer {σ₀ σg σ : KVState} (h0 : σ₀.kvs = []) (hg : KVExt σ₀ σg) (h : KVExt σ₀ σ)
    (hp : σg.changes <+: σ.changes) (hr : kvRevFits σ.rev) (k : GoString) (hm : modOf k σ.kvs ≠ modOf k σg.kvs) :
    match findKey k σ.kvs with
    | none => modOf k σg.kvs ≠ W64 0
    | some v => sint.Z (modOf k σg.kvs) < sint.Z v.modRev := by
  unfold kvRevFits at hr
  rcases findKey_later hg h hp k with e | e
  · exact absurd (by unfold modOf; rw [e]) hm
  · cases hf : findKey k σ.kvs with
    | none =>
      simp only []
      intro hz; apply hm; rw [hz]; simp [modOf, hf]
    | some v =>
      obtain ⟨r, h1, h2, h3⟩ := e v hf
      simp only []
      rw [h3]
      cases hf' : findKey k σg.kvs with
      | none =>
        simp only [modOf, hf', Option.map_none, Option.getD_none]
        word
      | some w =>
        obtain ⟨r', h1', h2', h3'⟩ := findKey_rev h0 hg k w hf'
        simp only [modOf, hf', Option.map_some, Option.getD_some, h3']
        word

/-- A counter that is there is at a mod revision that is not `0`. -/
theorem kube_modOf_ne {σ₀ σg : KVState} (h0 : σ₀.kvs = []) (hg : KVExt σ₀ σg) (hr : kvRevFits σg.rev) (k : GoString)
    (v : EtcdKv) (hf : findKey k σg.kvs = some v) : modOf k σg.kvs ≠ W64 0 := by
  obtain ⟨r, h1, h2, h3⟩ := findKey_rev h0 hg k v hf
  unfold kvRevFits at hr
  simp only [modOf, hf, Option.map_some, Option.getD_some, h3]
  word

end pure

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The workload's invariant** (`KubeWorkDefs.lean`), with the owner's half of its prefix's key-values. -/
def kubeInv (γ : KubeNames) (γv : GName) : IProp GF :=
  inv (client.kvClientN .@ "op") iprop(∃ v : List EtcdKv, ghostVar γv (1 : Qp).half v ∗ kubeW γ v)

instance kubeInv_persistent (γ : KubeNames) (γv : GName) : Persistent (kubeInv (GF := GF) γ γv) := by
  unfold kubeInv; infer_instance

/-- **The workload's hold on the shared KV** (persistent): its prefix and its invariant. -/
def kubeKV (γ : KubeNames) (γk : KVNames) (γh : GName) (σ₀ : KVState) : IProp GF :=
  iprop(∃ γv : GName, kvPfxH γk kubePfx γv (fun _ => True) γh σ₀ ∗ kubeInv γ γv ∗ ⌜1 ≤ σ₀.rev ∧ σ₀.kvs = []⌝)

instance kubeKV_persistent (γ : KubeNames) (γk : KVNames) (γh : GName) (σ₀ : KVState) :
    Persistent (kubeKV (GF := GF) γ γk γh σ₀) := by
  unfold kubeKV; infer_instance

/-- **What a read learns** (persistent): the state is of the history, after the changes `l0`; its sum is the log's,
after `F0`. -/
def kubeSaw (γ : KubeNames) (γh : GName) (σ₀ : KVState) (l0 : List (List mvcc.Change)) (F0 : List Nat)
    (σ : KVState) : IProp GF :=
  iprop(mirSeen γh σ₀ σ ∗ ⌜l0 <+: σ.changes⌝ ∗ kubeSnap γ F0 (pfxView kubePfx σ))

instance kubeSaw_persistent (γ : KubeNames) (γh : GName) (σ₀ : KVState) (l0 : List (List mvcc.Change))
    (F0 : List Nat) (σ : KVState) : Persistent (kubeSaw (GF := GF) γ γh σ₀ l0 F0 σ) := by
  unfold kubeSaw; infer_instance

/-- **A read's update.** -/
theorem kubeReadAu (γ : KubeNames) (γk : KVNames) (γh : GName) (σ₀ : KVState) (l0 : List (List mvcc.Change))
    (F0 : List Nat) :
    kubeKV (GF := GF) γ γk γh σ₀ ∗ monoListLbOwn γh l0 ∗ monoListLbOwn γ.log F0 ⊢
      kvReadAu γk (kubeSaw γ γh σ₀ l0 F0) := by
  iintro ⟨#H, #Hl0, #HF0⟩
  iunfold kubeKV at H
  icases H with ⟨%γv, #Hp, #Hi, %h1⟩
  iunfold kubeInv at Hi
  iapply (kvPfx_readAuH γk kubePfx γv (fun _ => True) γh σ₀ "op" (by decide) (kubeW γ) l0 (kubeSaw γ γh σ₀ l0 F0))
  isplitr
  · iexact Hp
  isplitr
  · iexact Hi
  isplitr
  · iexact Hl0
  iintro !> %σ %Hh #Hlb HW
  ihave ⟨HW, #Hs⟩ := kubeW_snap γ F0 (pfxView kubePfx σ) $$ [HW]
  · iframe HW HF0
  imodintro
  iframe HW
  imodintro
  iunfold kubeSaw
  iframe Hs
  iunfold mirSeen
  iframe Hlb
  ipureintro
  exact ⟨⟨Hh.2.1, Nat.le_trans h1.1 Hh.2.1.rev_le⟩, Hh.1⟩

/-- `kubeReadAu` from no bound. -/
theorem kubeReadAu0 (γ : KubeNames) (γk : KVNames) (γh : GName) (σ₀ : KVState) :
    kubeKV (GF := GF) γ γk γh σ₀ ⊢ |==> kvReadAu γk (kubeSaw γ γh σ₀ [] []) := by
  iintro #H
  imod (monoListLbOwn_nil (GF := GF) (A := List mvcc.Change) γh) with #Hl0
  imod (monoListLbOwn_nil (GF := GF) (A := Nat) γ.log) with #HF0
  imodintro
  iapply kubeReadAu γ γk γh σ₀ [] []
  iframe #

/-- **At the revision `rev` the counter `k` was `o`** (persistent). -/
def kubeWas (γh : GName) (σ₀ : KVState) (k : GoString) (rev : w64) (o : Option EtcdKv) : IProp GF :=
  iprop(∃ σ : KVState, mirSeen γh σ₀ σ ∗ ⌜rev = W64 (σ.rev : Int) ∧ σ.rev < 2 ^ 63 ∧ findKey k σ.kvs = o⌝)

instance kubeWas_persistent (γh : GName) (σ₀ : KVState) (k : GoString) (rev : w64) (o : Option EtcdKv) :
    Persistent (kubeWas (GF := GF) γh σ₀ k rev o) := by
  unfold kubeWas; infer_instance

/-- **So a read there finds it.** -/
theorem kubeWas_read (γh : GName) (σ₀ σ : KVState) (k : GoString) (rev : w64) (o : Option EtcdKv)
    (hle : σ.readRev rev ≤ σ.rev) :
    kubeWas (GF := GF) γh σ₀ k rev o ∗ mirSeen γh σ₀ σ ⊢ ⌜findKey k (σ.at (σ.readRev rev)).kvs = o⌝ := by
  iintro ⟨H, #Hs⟩
  iunfold kubeWas at H
  icases H with ⟨%σ', #Hs', %h⟩
  obtain ⟨h1, h2, h3⟩ := h
  ihave %He := mirSeen_at γh σ₀ σ' σ σ'.rev $$ Hs' Hs
  iunfold mirSeen at Hs'
  icases Hs' with ⟨%h4, -⟩
  ipureintro
  have hr : σ.readRev rev = σ'.rev := by
    unfold KVState.readRev
    have h5 := h4.2
    rw [h1, ite_eq_right (by word)]; word
  rw [hr] at hle ⊢
  rw [← He (Nat.le_refl _) hle, ← h3]; rfl

/-- What a write learns when its update fires at `σ`, after the state `σg` read, `σ'` being the state after it: both are
of the history; if the counter was at the revision read the request is logged, else its token comes back. -/
def kubeWrote (γ : KubeNames) (γh : GName) (σ₀ σg : KVState) (k : GoString) (i : Nat) (d : Int) (σ σ' : KVState) :
    IProp GF :=
  iprop(mirSeen γh σ₀ σ ∗ mirSeen γh σ₀ σ' ∗ ⌜σg.changes <+: σ.changes ∧ kvRoom σ⌝ ∗
    if modOf k σ.kvs = modOf k σg.kvs then kubeDone γ i else kubeTok γ i d)

/-- **A write's update**, from its step on the counter `k` read at `σg`: `f` changes nothing unless the counter is at the
revision read, and then moves the sum by `d`, the counters staying numbers. -/
theorem kubeWriteAu (γ : KubeNames) (γk : KVNames) (γh : GName) (σ₀ σg : KVState) (l0 : List (List mvcc.Change))
    (F0 : List Nat) (k : GoString) (i : Nat) (d : Int) (f : KVState → KVState) (hf : PfxLocal kubePfx f)
    (hno : ∀ σ, modOf k σ.kvs ≠ modOf k σg.kvs → f σ = σ)
    (hyes : ∀ σ, findKey k σ.kvs = findKey k σg.kvs →
      kubeSum (pfxView kubePfx (f σ)) = kubeSum (pfxView kubePfx σ) + d ∧
        ((∀ x ∈ pfxView kubePfx σ, kubeKvOk x) →
          ∀ x ∈ pfxView kubePfx (f σ), kubeKvOk x)) :
    kubeKV (GF := GF) γ γk γh σ₀ ∗ kubeSaw γ γh σ₀ l0 F0 σg ∗ kubeTok γ i d ⊢
      AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γk (f σ) ∗ ⌜kvRoom σ⌝, COMM kubeWrote γ γh σ₀ σg k i d σ (f σ) }> := by
  iintro ⟨#H, #Hsaw, Ht⟩
  iunfold kubeKV at H
  icases H with ⟨%γv, #Hp, #Hi, %h1⟩
  iunfold kubeInv at Hi
  iunfold kubeSaw at Hsaw
  icases Hsaw with ⟨#Hseen, -, -⟩
  iunfold mirSeen at Hseen
  icases Hseen with ⟨%hg, #Hlg⟩
  iapply (kvPfx_au1HL γk kubePfx γv (fun _ => True) γh σ₀ "op" (by decide) (kubeW γ) σg.changes f hf
    (fun _ _ _ _ _ _ _ => trivial) (fun σ => kubeWrote γ γh σ₀ σg k i d σ (f σ)))
  isplitr
  · iexact Hp
  isplitr
  · iexact Hi
  isplitr
  · iright; iexact Hlg
  iintro %σ %Hh #Hlb HW
  obtain ⟨hpre, hext, -, hroom⟩ := Hh
  obtain ⟨hc, hb, new, hnew, -⟩ := hf.2 σ
  have hp' : σ.changes <+: (f σ).changes := by rw [hnew]; exact List.prefix_append _ _
  have hext' : KVExt σ₀ (f σ) := ⟨by rw [hc]; exact hext.1, by rw [hb]; exact hext.2.1, hext.2.2.trans hp'⟩
  ihave #Hs1 : mirSeen γh σ₀ σ $$ []
  · iunfold mirSeen
    isplitr
    · ipureintro; exact ⟨hext, Nat.le_trans h1.1 hext.rev_le⟩
    iapply monoListLbOwn_le _ hp' $$ Hlb
  ihave #Hs2 : mirSeen γh σ₀ (f σ) $$ []
  · iunfold mirSeen
    isplitr
    · ipureintro; exact ⟨hext', Nat.le_trans h1.1 hext'.rev_le⟩
    iexact Hlb
  by_cases hm : modOf k σ.kvs = modOf k σg.kvs
  · have hy := hyes σ (kube_same h1.2 hg.1 hext hpre hroom k hm)
    imod (kubeW_fire γ _ _ i d hy.1 hy.2) $$ [HW Ht] with ⟨HW, #Hd⟩
    · iframe
    imodintro
    iframe HW
    iunfold kubeWrote
    rw [ite_eq_left hm]
    iframe Hs1 Hs2 Hd
    ipureintro; exact ⟨hpre, hroom⟩
  · imodintro
    rw [hno σ hm]
    iframe HW
    iunfold kubeWrote
    rw [ite_eq_right hm]
    iframe Hs1 Ht
    ipureintro; exact ⟨hpre, hroom⟩

/-- **The increment's update** (`OptimisticPut` of the number read plus one). -/
theorem kubePutAu (γ : KubeNames) (γk : KVNames) (γh : GName) (σ₀ σg : KVState) (l0 : List (List mvcc.Change))
    (F0 : List Nat) (k : GoString) (hk : kubePfx <+: k) (hkl : k.length ≤ 128) (ho : kubeOpt (findKey k σg.kvs))
    (i : Nat) :
    let op : KVOp := .txn (kubernetes.optPutTxn k (kubeStr (kubeN (findKey k σg.kvs) + 1)) (modOf k σg.kvs) true)
    kubeKV (GF := GF) γ γk γh σ₀ ∗ kubeSaw γ γh σ₀ l0 F0 σg ∗ kubeTok γ i 1 ⊢
      AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γk (kvOpStep op σ) ∗ ⌜kvRoom σ⌝, COMM kubeWrote γ γh σ₀ σg k i 1 σ (kvOpStep op σ) }> := by
  intro op
  have hN := kubeN_le ho
  apply kubeWriteAu γ γk γh σ₀ σg l0 F0 k i 1 (kvOpStep op) (pfxLocal_optPut _ _ _ _ hk)
  · intro σ hm; rw [kvOpStep_optPut, ite_eq_right hm]
  · intro σ hs
    have hm : modOf k σ.kvs = modOf k σg.kvs := by unfold modOf; rw [hs]
    rw [kvOpStep_optPut, ite_eq_left hm]
    constructor
    · rw [kubeSum_put σ k _ _ hk, kubeNum_str _ (by omega), kubeAtKey_eq (by rw [hs]; exact ho), hs]; omega
    · intro hv x hx
      have hx' := (List.mem_filter.1 hx).1
      rw [KVState.commit_kvs σ _ (by simp)] at hx'
      simp only [mvcc.applyChanges, List.foldl_cons, List.foldl_nil, mvcc.applyChange] at hx'
      rcases mem_putKv hx' with rfl | hx'
      · exact ⟨by rw [putKvNew_key]; exact hkl, _, by omega, by omega, putKvNew_value _ _ _ _ _⟩
      · exact hv x (List.mem_filter.2 ⟨hx', (List.mem_filter.1 hx).2⟩)

/-- **The delete's update** (`OptimisticDelete` of a counter that is there). -/
theorem kubeDelAu (γ : KubeNames) (γk : KVNames) (γh : GName) (σ₀ σg : KVState) (l0 : List (List mvcc.Change))
    (F0 : List Nat) (k : GoString) (hk : kubePfx <+: k) (ho : kubeOpt (findKey k σg.kvs))
    (hrev : modOf k σg.kvs ≠ W64 0) (i : Nat) :
    let op : KVOp := .txn (kubernetes.optDelTxn k (modOf k σg.kvs) true)
    let d : Int := - (kubeN (findKey k σg.kvs) : Int)
    kubeKV (GF := GF) γ γk γh σ₀ ∗ kubeSaw γ γh σ₀ l0 F0 σg ∗ kubeTok γ i d ⊢
      AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γk (kvOpStep op σ) ∗ ⌜kvRoom σ⌝, COMM kubeWrote γ γh σ₀ σg k i d σ (kvOpStep op σ) }> := by
  intro op d
  apply kubeWriteAu γ γk γh σ₀ σg l0 F0 k i d (kvOpStep op) (pfxLocal_optDel _ _ _ hrev hk)
  · intro σ hm; rw [kvOpStep_optDel k _ hrev, ite_eq_right hm]
  · intro σ hs
    have hm : modOf k σ.kvs = modOf k σg.kvs := by unfold modOf; rw [hs]
    rw [kvOpStep_optDel k _ hrev, ite_eq_left hm]
    constructor
    · rw [kubeSum_del σ k hk, kubeAtKey_eq (by rw [hs]; exact ho), hs]; omega
    · intro hv x hx
      have hx' := (List.mem_filter.1 hx).1
      rw [KVState.commit_kvs σ _ (by simp)] at hx'
      simp only [mvcc.applyChanges, List.foldl_cons, List.foldl_nil, mvcc.applyChange] at hx'
      exact hv x (List.mem_filter.2 ⟨(List.mem_filter.1 hx').1, (List.mem_filter.1 hx).2⟩)

end ghost

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The workload's ghost state, allocated** from its prefix and the owner's half: nothing recorded, no request. -/
theorem kubeKV_alloc (γk : KVNames) (γv γh : GName) (σ₀ : KVState) (h1 : 1 ≤ σ₀.rev ∧ σ₀.kvs = []) (E : CoPset) :
    kvPfxH (Gg := hG.goose_globalGS) (GF := GF) γk kubePfx γv (fun _ => True) γh σ₀ ∗
      ghostVar (GF := GF) γv (1 : Qp).half ([] : List EtcdKv) ={E}=∗
      ∃ γ : KubeNames, kubeKV (Gg := hG.goose_globalGS) γ γk γh σ₀ ∗ kubeRec γ (0, 0, 0, 0, []) ∗
        [∗list] c ∈ List.range 4, kubeSlot γ c (0, none) := by
  iintro ⟨#Hp, Hh⟩
  imod (mono_list_own_alloc (GF := GF) ([] : List KReq)) with ⟨%γe, He, -⟩
  imod (mono_list_own_alloc (GF := GF) ([] : List Nat)) with ⟨%γl, Hl, -⟩
  imod (ghostVar_alloc (GF := GF) ((0, 0, 0, 0, []) : KTally)) with ⟨%γt, Ht⟩
  icases (ghostVar_split_half γt 1 _).1 $$ Ht with ⟨Ht, Ht'⟩
  imod (ghostVar_alloc (GF := GF) ((0, none) : KSlot)) with ⟨%g0, H0⟩
  imod (ghostVar_alloc (GF := GF) ((0, none) : KSlot)) with ⟨%g1, H1⟩
  imod (ghostVar_alloc (GF := GF) ((0, none) : KSlot)) with ⟨%g2, H2⟩
  imod (ghostVar_alloc (GF := GF) ((0, none) : KSlot)) with ⟨%g3, H3⟩
  icases (ghostVar_split_half g0 1 _).1 $$ H0 with ⟨H0, H0'⟩
  icases (ghostVar_split_half g1 1 _).1 $$ H1 with ⟨H1, H1'⟩
  icases (ghostVar_split_half g2 1 _).1 $$ H2 with ⟨H2, H2'⟩
  icases (ghostVar_split_half g3 1 _).1 $$ H3 with ⟨H3, H3'⟩
  imod (inv_alloc (client.kvClientN .@ "op") E
      iprop(∃ v : List EtcdKv, ghostVar (GF := GF) γv (1 : Qp).half v ∗ kubeW ⟨γe, γl, γt, [g0, g1, g2, g3]⟩ v))
      $$ [Hh He Hl Ht H0 H1 H2 H3] with #Hinv
  · inext
    iexists []
    iframe Hh
    iunfold kubeW
    iexists [], [], fun _ => .fly, (0, 0, 0, 0, []), fun _ => (0, none)
    iframe He Hl Ht
    isplitr
    · iunfold kubeToks; iapply BigSepL.bigSepL_nil.2; itrivial
    isplitl
    · iunfold kubeSlots
      simp only []
      iframe H0 H1 H2 H3
    ipureintro
    exact ⟨Ledger.init, ⟨rfl, by simp⟩, rfl⟩
  imodintro
  iexists ⟨γe, γl, γt, [g0, g1, g2, g3]⟩
  isplitr
  · iunfold kubeKV
    iexists γv
    iframe Hp
    isplitr
    · iunfold kubeInv; iexact Hinv
    ipureintro; exact h1
  isplitl [Ht']
  · iunfold kubeRec; iexact Ht'
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl]
  isplitl [H0']
  · iunfold kubeSlot; iexists g0; iframe H0'; ipureintro; rfl
  isplitl [H1']
  · iunfold kubeSlot; iexists g1; iframe H1'; ipureintro; rfl
  isplitl [H2']
  · iunfold kubeSlot; iexists g2; iframe H2'; ipureintro; rfl
  isplitl [H3']
  · iunfold kubeSlot; iexists g3; iframe H3'; ipureintro; rfl
  iapply BigSepL.bigSepL_nil.2
  itrivial

/-- **A step on the invariant.** -/
theorem kubeInv_upd (γ : KubeNames) (γv : GName) (P Q : IProp GF)
    (h : ∀ v, kubeW (Gg := hG.goose_globalGS) γ v ∗ P ⊢ |==> (kubeW (Gg := hG.goose_globalGS) γ v ∗ Q)) : kubeInv (Gg := hG.goose_globalGS) γ γv ∗ P ⊢ |={⊤}=> Q := by
  iintro ⟨#Hinv, HP⟩
  iunfold kubeInv at Hinv
  imod inv_acc (E := ⊤) CoPset.subseteq_top $$ Hinv with ⟨H, Hclose⟩
  icases H with >H
  icases H with ⟨%v, Hv, HW⟩
  imod (h v) $$ [HW HP] with ⟨HW, HQ⟩
  · iframe
  imod Hclose $$ [Hv HW] with -
  · inext; iexists v; iframe
  imodintro; iexact HQ

end alloc

/-! ## The orchestrator's share (global) -/

section shares
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

/-- **kube's orchestrator share at the endpoints `eps`** (`RunKube.spec`'s; see `KubeWorkDefs.lean`). -/
def kubeShare (eps : List GoString) : IProp GF :=
  iprop(∃ (Γ : DistView) (γ γh : GName) (σ₀ : KVState),
    ⌜Γ.auth = false ∧ 1 ≤ σ₀.rev ∧ σ₀.kvs = []⌝ ∗ membersAt eps Γ ∗
    kvPfxH Γ.kv kubePfx γ (fun _ => True) γh σ₀ ∗ ghostVar γ (1 : Qp).half ([] : List EtcdKv))

end shares

end etcd_dist_client
end EtcdGrove
end Perennial
