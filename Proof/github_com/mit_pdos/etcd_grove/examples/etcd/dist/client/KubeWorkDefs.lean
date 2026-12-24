/- Lean-first (no Rocq counterpart).

# The kube workload of `examples/etcd/dist/client`: its invariant (#102 item 15, 2026-12-24)

`RunKube` runs on its orchestrator machine against every member's client endpoint, at the cluster's view `Γ`, owning the
prefix `op/` of the cluster's shared KV (`etcd_dist.kvPfxH`) beside the other workloads' prefixes.

**The argument.** Each request is numbered when it is made, with the change it would make to the counters' sum: `1` for a
put, minus the count read for a delete. The store logs the number of each request that takes effect: once at most, and
only if the counter is still at the revision read, so its change is the one promised. So the sum is the logged requests'.
When a request ends, its client records how: applied (it is in the log), refused (it never will be) or failed (it may be
logged at any later time, or never). With no request in flight, the log holds every applied request, no refused one and
some of the failed ones, which bounds the sum (`Ledger.bounds`). A failed request that lands later, even during
`kubeCheck`, keeps it within them.

**The invariant** (`kubeInv`, namespace `kvClientN.@"op"`; `kubeW` over the prefix's key-values):
- `es`, the requests so far (append-only): each a token's name and its change. The token is with the request's update,
  which gives it up to log the request; it stays in the invariant for a logged and for a refused one;
- `F`, the log (append-only): the counters' sum is its requests' (`KubeSt`);
- half of what the clients recorded (`tl`), the other half beside the `kubeTally`'s fields; for each client, half of its
  count of requests and its request in flight (`sl`), the other half with its `kubeStep` (`kubeSlot`);
- the pure facts that tie them (`Ledger`).

**What a read learns** (`kubeSnap`, persistent): lower bounds of the requests and of the log, the state's sum the log's.

**The share** (what the start supplies; global): `kubeShare eps`: mirror's, for the prefix `op/`, from a start without
key-values.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MirrorWorkDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KubeModel
public import Perennial.Ghost.Token

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist

/-- The workload's ghost names. -/
structure KubeNames where
  es : GName
  log : GName
  tl : GName
  sl : List GName

section pure
variable [GooseExts]

/-- **A counter**: a short key, holding the decimal form of a positive number. -/
def kubeKvOk (x : EtcdKv) : Prop :=
  x.key.length ≤ 128 ∧ ∃ m : Nat, 0 < m ∧ m < 2 ^ 63 ∧ x.value = kubeStr m

/-- **The counters are the log's**: their sum is the logged requests', each a counter. -/
def KubeSt (es : List KReq) (F : List Nat) (v : List EtcdKv) : Prop :=
  kubeSum v = logSum (dOf es) F ∧ ∀ x ∈ v, kubeKvOk x

/-- A counter's number is at most the sum. -/
theorem KubeSt.num_le {es : List KReq} {F : List Nat} {v : List EtcdKv} (h : KubeSt es F v) :
    ∀ x ∈ v, 0 < kubeNum x.value ∧ kubeNum x.value ≤ logSum (dOf es) F := by
  have hp : ∀ x ∈ v, 0 < kubeNum x.value := by
    intro x hx
    obtain ⟨-, m, h1, h2, h3⟩ := h.2 x hx
    rw [h3, kubeNum_str m h2]; omega
  rw [← h.1]
  clear h
  have hnn : ∀ v : List EtcdKv, (∀ x ∈ v, 0 < kubeNum x.value) → 0 ≤ kubeSum v := by
    intro v hv
    induction v with
    | nil => simp [kubeSum]
    | cons y ys ih =>
      have h1 := hv y List.mem_cons_self
      have h2 := ih fun x hx => hv x (List.mem_cons_of_mem _ hx)
      simp only [kubeSum, List.map_cons, List.sum_cons] at h2 ⊢; omega
  induction v with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx
    have h1 := hp y List.mem_cons_self
    have h2 := hnn ys fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have e : kubeSum (y :: ys) = kubeNum y.value + kubeSum ys := by simp [kubeSum]
    rw [e]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h1, by omega⟩
    · obtain ⟨h3, h4⟩ := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) x hx
      exact ⟨h3, by omega⟩

end pure

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- Whether request `i`'s token is in the invariant: it was logged or refused. -/
def kubeHeld (F : List Nat) (st : Nat → KSt) (i : Nat) : Prop := i ∈ F ∨ st i = .no

instance (F : List Nat) (st : Nat → KSt) (i : Nat) : Decidable (kubeHeld F st i) := by
  unfold kubeHeld; infer_instance

/-- The requests' tokens in the invariant. -/
def kubeToks (es : List KReq) (F : List Nat) (st : Nat → KSt) : IProp GF :=
  iprop([∗list] i ↦ e ∈ es, if kubeHeld F st i then token e.1 else emp)

/-- The clients' halves in the invariant. -/
def kubeSlots (γ : KubeNames) (sl : Nat → KSlot) : IProp GF :=
  iprop([∗list] c ↦ g ∈ γ.sl, ghostVar g (1 : Qp).half (sl c))

/-- **The workload's invariant over its key-values `v`** (see the file header). -/
def kubeW (γ : KubeNames) (v : List EtcdKv) : IProp GF :=
  iprop(∃ (es : List KReq) (F : List Nat) (st : Nat → KSt) (tl : KTally) (sl : Nat → KSlot),
    monoListAuthOwn γ.es 1 es ∗ monoListAuthOwn γ.log 1 F ∗ kubeToks es F st ∗
    ghostVar γ.tl (1 : Qp).half tl ∗ kubeSlots γ sl ∗
    ⌜Ledger es F st tl sl ∧ KubeSt es F v ∧ γ.sl.length = 4⌝)

instance kubeW_timeless (γ : KubeNames) (v : List EtcdKv) : Timeless (kubeW (GF := GF) γ v) := by
  haveI : ∀ (F : List Nat) (st : Nat → KSt) (i : Nat) (e : KReq),
      Timeless (if kubeHeld F st i then token e.1 else (emp : IProp GF)) := by
    intro F st i e; split <;> infer_instance
  unfold kubeW kubeToks kubeSlots; infer_instance

/-- **A client's half**: how many requests it has made, and the one in flight. -/
def kubeSlot (γ : KubeNames) (c : Nat) (s : KSlot) : IProp GF :=
  iprop(∃ g : GName, ⌜γ.sl[c]? = some g⌝ ∗ ghostVar g (1 : Qp).half s)

/-- What the clients recorded: the half beside the tally's fields. -/
def kubeRec (γ : KubeNames) (tl : KTally) : IProp GF := ghostVar γ.tl (1 : Qp).half tl

/-- **The right to log request `i`**, of change `d`, once. -/
def kubeTok (γ : KubeNames) (i : Nat) (d : Int) : IProp GF :=
  iprop(∃ g : GName, token g ∗ monoListIdxOwn γ.es i ((g, d) : KReq))

/-- **Request `i` is of change `d`** (persistent). -/
def kubeIs (γ : KubeNames) (i : Nat) (d : Int) : IProp GF :=
  iprop(∃ g : GName, monoListIdxOwn γ.es i ((g, d) : KReq))

/-- **Request `i` was applied** (persistent). -/
def kubeDone (γ : KubeNames) (i : Nat) : IProp GF := iprop(∃ k : Nat, monoListIdxOwn γ.log k i)

/-- **What a read of the key-values `v` learns** (persistent). -/
def kubeSnap (γ : KubeNames) (F0 : List Nat) (v : List EtcdKv) : IProp GF :=
  iprop(∃ (es : List KReq) (F : List Nat), monoListLbOwn γ.es es ∗ monoListLbOwn γ.log F ∗
    ⌜F0 <+: F ∧ (∀ i ∈ F, i < es.length) ∧ KubeSt es F v ∧ logSum (dOf es) F ≤ 160⌝)

instance kubeIs_persistent (γ : KubeNames) (i : Nat) (d : Int) : Persistent (kubeIs (GF := GF) γ i d) := by
  unfold kubeIs monoListIdxOwn; infer_instance
instance kubeDone_persistent (γ : KubeNames) (i : Nat) : Persistent (kubeDone (GF := GF) γ i) := by
  unfold kubeDone monoListIdxOwn; infer_instance
instance kubeSnap_persistent (γ : KubeNames) (F0 : List Nat) (v : List EtcdKv) :
    Persistent (kubeSnap (GF := GF) γ F0 v) := by
  unfold kubeSnap; infer_instance

theorem kubeTok_is (γ : KubeNames) (i : Nat) (d : Int) : kubeTok (GF := GF) γ i d ⊢ kubeIs γ i d := by
  iintro H
  iunfold kubeTok at H
  icases H with ⟨%g, -, Hi⟩
  iunfold kubeIs
  iexists g; iexact Hi

/-- A client's half and the invariant's agree; both change together. -/
theorem kubeSlots_acc (γ : KubeNames) (sl : Nat → KSlot) (c : Nat) (s : KSlot) :
    kubeSlots (GF := GF) γ sl ∗ kubeSlot γ c s ⊢
      ⌜sl c = s⌝ ∗ ∀ s', |==> (kubeSlots γ (upd sl c s') ∗ kubeSlot γ c s') := by
  iintro ⟨Hs, H⟩
  iunfold kubeSlot at H
  icases H with ⟨%g, %hg, H⟩
  iunfold kubeSlots at Hs
  icases (BigSepL.bigSepL_delete_cond hg).1 $$ Hs with ⟨Hc, Hs⟩
  ihave %He := ghostVar_agree g (sl c) _ s _ $$ Hc H
  isplitr
  · ipureintro; exact He
  iintro %s'
  imod (ghostVar_update_halves s' g (sl c) s) $$ Hc H with ⟨Hc, H⟩
  imodintro
  isplitl [Hs Hc]
  · iunfold kubeSlots
    iapply (BigSepL.bigSepL_delete_cond hg).2
    rw [upd_eq]
    iframe Hc
    have h : ([∗list] k ↦ y ∈ γ.sl, if k = c then emp else ghostVar (GF := GF) y (1 : Qp).half (sl k)) ⊢
        [∗list] k ↦ y ∈ γ.sl, if k = c then emp else ghostVar y (1 : Qp).half (upd sl c s' k) := by
      apply BigSepL.bigSepL_mono
      intro k y _
      by_cases hk : k = c
      · rw [ite_eq_left hk, ite_eq_left hk]
      · rw [ite_eq_right hk, ite_eq_right hk, upd_ne _ _ hk]
    iapply h $$ Hs
  · iunfold kubeSlot
    iexists g
    iframe H
    ipureintro; exact hg

/-- A client's half and the invariant's agree. -/
theorem kubeSlots_agree (γ : KubeNames) (sl : Nat → KSlot) (c : Nat) (s : KSlot) :
    kubeSlots (GF := GF) γ sl ∗ kubeSlot γ c s ⊢ kubeSlots γ sl ∗ ⌜sl c = s⌝ := by
  iintro ⟨Hs, H⟩
  iunfold kubeSlot at H
  icases H with ⟨%g, %hg, H⟩
  iunfold kubeSlots at Hs
  icases (BigSepL.bigSepL_delete_cond hg).1 $$ Hs with ⟨Hc, Hs⟩
  ihave %He := ghostVar_agree g (sl c) _ s _ $$ Hc H
  isplitl
  · iunfold kubeSlots
    iapply (BigSepL.bigSepL_delete_cond hg).2
    iframe Hc Hs
  · ipureintro; exact He

/-- Tokens that stay where they are. -/
theorem kubeToks_congr {es : List KReq} {F F' : List Nat} {st st' : Nat → KSt}
    (h : ∀ i < es.length, (kubeHeld F st i ↔ kubeHeld F' st' i)) :
    kubeToks (GF := GF) es F st ⊢ kubeToks es F' st' := by
  unfold kubeToks
  apply BigSepL.bigSepL_mono
  intro k y hk
  have := h k (List.getElem?_eq_some_iff.1 hk).1
  by_cases hh : kubeHeld F st k
  · rw [ite_eq_left hh, ite_eq_left (this.1 hh)]
  · rw [ite_eq_right hh, ite_eq_right fun h' => hh (this.2 h')]

/-- A token outside the invariant: its request is neither logged nor refused. -/
theorem kubeToks_out {es : List KReq} {F : List Nat} {st : Nat → KSt} {i : Nat} {e : KReq} (hi : es[i]? = some e) :
    kubeToks (GF := GF) es F st ∗ token e.1 ⊢ ⌜¬ kubeHeld F st i⌝ := by
  iintro ⟨Hs, H⟩
  by_cases hh : kubeHeld F st i
  · iunfold kubeToks at Hs
    icases (BigSepL.bigSepL_delete_cond hi).1 $$ Hs with ⟨Hc, -⟩
    rw [ite_eq_left hh]
    iexfalso
    iapply token_exclusive e.1 $$ Hc H
  · ipureintro; exact hh

/-- A token goes in. -/
theorem kubeToks_in {es : List KReq} {F F' : List Nat} {st st' : Nat → KSt} {i : Nat} {e : KReq}
    (hi : es[i]? = some e) (hin : kubeHeld F' st' i)
    (h : ∀ j < es.length, j ≠ i → (kubeHeld F st j ↔ kubeHeld F' st' j)) :
    kubeToks (GF := GF) es F st ∗ token e.1 ⊢ kubeToks es F' st' := by
  iintro ⟨Hs, H⟩
  iunfold kubeToks at Hs
  icases (BigSepL.bigSepL_delete_cond hi).1 $$ Hs with ⟨-, Hs⟩
  iunfold kubeToks
  iapply (BigSepL.bigSepL_delete_cond hi).2
  rw [ite_eq_left hin]
  iframe H
  have hm : ([∗list] k ↦ y ∈ es, if k = i then emp else if kubeHeld F st k then token (GF := GF) y.1 else emp) ⊢
      [∗list] k ↦ y ∈ es, if k = i then emp else if kubeHeld F' st' k then token y.1 else emp := by
    apply BigSepL.bigSepL_mono
    intro k y hk
    by_cases hki : k = i
    · rw [ite_eq_left hki, ite_eq_left hki]
    · rw [ite_eq_right hki, ite_eq_right hki]
      have := h k (List.getElem?_eq_some_iff.1 hk).1 hki
      by_cases hh : kubeHeld F st k
      · rw [ite_eq_left hh, ite_eq_left (this.1 hh)]
      · rw [ite_eq_right hh, ite_eq_right fun h' => hh (this.2 h')]
  iapply hm $$ Hs

/-- **Client `c` makes a request** that would change the sum by `d`. -/
theorem kubeW_start (γ : KubeNames) (v : List EtcdKv) (c k : Nat) (hc : c < 4) (hk : k < 40) (d : Int)
    (hd : -160 ≤ d ∧ d ≤ 1) :
    kubeW (GF := GF) γ v ∗ kubeSlot γ c (k, none) ⊢
      |==> (kubeW γ v ∗ ∃ i : Nat, kubeSlot γ c (k + 1, some i) ∗ kubeTok γ i d) := by
  iintro ⟨HW, Hsl⟩
  iunfold kubeW at HW
  icases HW with ⟨%es, %F, %st, %tl, %sl, Hes, HF, Htk, Htl, Hsls, %H⟩
  obtain ⟨HL, HS, Hn⟩ := H
  icases (kubeSlots_acc γ sl c (k, none)) $$ [Hsls Hsl] with ⟨%Hs, Hupd⟩
  · iframe
  imod (token_alloc (GF := GF)) with ⟨%g, Hg⟩
  imod (monoListAuthOwn_update_app [((g, d) : KReq)]) $$ Hes with ⟨Hes, #Hlb⟩
  imod Hupd $$ %(k + 1, some es.length) with ⟨Hsls, Hsl⟩
  have hi : (es ++ [((g, d) : KReq)])[es.length]? = some (g, d) := by simp
  ihave #Hix := monoListIdxOwn_get es.length ((g, d) : KReq) hi $$ Hlb
  imodintro
  isplitl [Hes HF Htk Htl Hsls]
  · iunfold kubeW
    iexists es ++ [((g, d) : KReq)], F, upd st es.length .fly, tl, upd sl c (k + 1, some es.length)
    iframe Hes HF Htl Hsls
    isplitl [Htk]
    · iunfold kubeToks
      iapply BigSepL.bigSepL_snoc.2
      have hnh : ¬ kubeHeld F (upd st es.length .fly) es.length := by
        unfold kubeHeld; rw [upd_eq]
        rintro (h | h)
        · have := HL.lt _ h; omega
        · cases h
      rw [ite_eq_right hnh]
      isplitl
      · have h := kubeToks_congr (GF := GF) (es := es) (F := F) (F' := F) (st := st) (st' := upd st es.length .fly)
          (fun i hi => by unfold kubeHeld; rw [upd_ne _ _ (by omega)])
        unfold kubeToks at h
        iapply h
        iunfold kubeToks at Htk
        iexact Htk
      · itrivial
    ipureintro
    refine ⟨HL.start hc Hs hk g d hd, ⟨?_, HS.2⟩, Hn⟩
    rw [HS.1]
    exact logSum_congr fun i hi => (dOf_append es _ (HL.lt i hi)).symm
  · iexists es.length
    iframe Hsl
    iunfold kubeTok
    iexists g
    iframe Hg Hix

/-- **A request takes effect**: the sum moves by its change, the counters stay numbers. -/
theorem kubeW_fire (γ : KubeNames) (v v' : List EtcdKv) (i : Nat) (d : Int) (hsum : kubeSum v' = kubeSum v + d)
    (hvals : (∀ x ∈ v, kubeKvOk x) →
      ∀ x ∈ v', kubeKvOk x) :
    kubeW (GF := GF) γ v ∗ kubeTok γ i d ⊢ |==> (kubeW γ v' ∗ kubeDone γ i) := by
  iintro ⟨HW, Ht⟩
  iunfold kubeW at HW
  icases HW with ⟨%es, %F, %st, %tl, %sl, Hes, HF, Htk, Htl, Hsls, %H⟩
  obtain ⟨HL, HS, Hn⟩ := H
  iunfold kubeTok at Ht
  icases Ht with ⟨%g, Hg, #Hix⟩
  ihave %hi := mono_list_auth_idx_lookup γ.es 1 es i ((g, d) : KReq) $$ Hes Hix
  ihave %hh := kubeToks_out (F := F) (st := st) hi $$ [Htk Hg]
  · iframe
  have hF : i ∉ F := fun h => hh (Or.inl h)
  have hno : st i ≠ .no := fun h => hh (Or.inr h)
  have hlt := (List.getElem?_eq_some_iff.1 hi).1
  imod (monoListAuthOwn_update_app [i]) $$ HF with ⟨HF, #Hlb⟩
  have hk : (F ++ [i])[F.length]? = some i := by simp
  ihave #Hd := monoListIdxOwn_get F.length i hk $$ Hlb
  imodintro
  isplitl
  · iunfold kubeW
    iexists es, F ++ [i], st, tl, sl
    iframe Hes HF Htl Hsls
    isplitl [Htk Hg]
    · iapply (kubeToks_in (F := F) (st := st) (F' := F ++ [i]) (st' := st) hi (Or.inl (by simp)) ?_) $$ [Htk Hg]
      · intro j _ hj
        unfold kubeHeld
        simp [hj]
      · iframe
    ipureintro
    refine ⟨HL.fire hlt hF hno, ⟨?_, hvals HS.2⟩, Hn⟩
    rw [hsum, HS.1, logSum_fire, dOf_eq hi]
  · iunfold kubeDone
    iexists F.length
    iexact Hd

/-- **Client `c`'s request ends**: applied (`kubeDone`), refused (its token comes back) or failed; the client records it. -/
theorem kubeW_finish (γ : KubeNames) (v : List EtcdKv) (c k i : Nat) (hc : c < 4) (d : Int) (tl : KTally) (t : KSt)
    (ht : t ≠ .fly) :
    kubeW (GF := GF) γ v ∗ kubeSlot γ c (k, some i) ∗ kubeRec γ tl ∗ kubeIs γ i d ∗
        (match t with
          | .ok => kubeDone γ i
          | .no => kubeTok γ i d
          | _ => emp) ⊢
      |==> (kubeW γ v ∗ kubeSlot γ c (k, none) ∗ kubeRec γ (recorded t d i tl)) := by
  iintro ⟨HW, Hsl, Hr, #His, Hend⟩
  iunfold kubeW at HW
  icases HW with ⟨%es, %F, %st, %tl', %sl, Hes, HF, Htk, Htl, Hsls, %H⟩
  obtain ⟨HL, HS, Hn⟩ := H
  iunfold kubeRec at Hr
  ihave %He := ghostVar_agree γ.tl tl' _ tl _ $$ Htl Hr
  subst He
  iunfold kubeIs at His
  icases His with ⟨%g, #Hix⟩
  ihave %hi := mono_list_auth_idx_lookup γ.es 1 es i ((g, d) : KReq) $$ Hes Hix
  have hlt := (List.getElem?_eq_some_iff.1 hi).1
  icases (kubeSlots_acc γ sl c (k, some i)) $$ [Hsls Hsl] with ⟨%Hs, Hupd⟩
  · iframe
  imod Hupd $$ %(k, none) with ⟨Hsls, Hsl⟩
  imod (ghostVar_update_halves (recorded t d i tl') γ.tl tl' tl') $$ Htl Hr with ⟨Htl, Hr⟩
  have hst : st i = .fly := (HL.slot c hc i (by rw [Hs])).2
  have hd : dOf es i = d := dOf_eq hi
  ihave ⟨Htk, HF, Hes, %Hf⟩ : kubeToks es F (upd st i t) ∗ monoListAuthOwn γ.log 1 F ∗
      monoListAuthOwn γ.es 1 es ∗ ⌜(t = .ok → i ∈ F) ∧ (t = .no → i ∉ F)⌝ $$ [Htk HF Hes Hend]
  · have hkeep : t ≠ .no → kubeToks (GF := GF) es F st ⊢ kubeToks es F (upd st i t) := by
      intro htn
      apply kubeToks_congr
      intro j _
      unfold kubeHeld
      by_cases hj : j = i
      · subst hj; rw [upd_eq, hst]; simp [htn]
      · rw [upd_ne _ _ hj]
    cases t with
    | fly => exact absurd rfl ht
    | ok =>
      simp only []
      iunfold kubeDone at Hend
      icases Hend with ⟨%q, #Hq⟩
      ihave %hq := mono_list_auth_idx_lookup γ.log 1 F q i $$ HF Hq
      ihave Htk := hkeep (by decide) $$ Htk
      iframe Htk HF Hes
      ipureintro
      exact ⟨fun _ => List.mem_of_getElem? hq, fun h => by (cases h)⟩
    | bad =>
      ihave Htk := hkeep (by decide) $$ Htk
      iframe Htk HF Hes
      ipureintro
      exact ⟨fun h => by (cases h), fun h => by (cases h)⟩
    | no =>
      simp only []
      iunfold kubeTok at Hend
      icases Hend with ⟨%g', Hg, #Hix'⟩
      ihave %hi' := mono_list_auth_idx_lookup γ.es 1 es i ((g', d) : KReq) $$ Hes Hix'
      ihave %hh := kubeToks_out (F := F) (st := st) hi' $$ [Htk Hg]
      · iframe
      iframe HF Hes
      isplitl
      · iapply (kubeToks_in (F := F) (st := st) (F' := F) (st' := upd st i .no) hi' (Or.inr (upd_eq _ _ _)) ?_) $$ [Htk Hg]
        · intro j _ hj
          unfold kubeHeld
          rw [upd_ne _ _ hj]
        · iframe
      ipureintro
      exact ⟨fun h => by (cases h), fun _ h => hh (Or.inl h)⟩
  have hL := HL.finish hc Hs t ht Hf.1 Hf.2
  rw [hd] at hL
  imodintro
  iframe Hsl
  isplitl [Hes HF Htk Htl Hsls]
  · iunfold kubeW
    iexists es, F, upd st i t, recorded t d i tl', upd sl c (k, none)
    iframe Hes HF Htk Htl Hsls
    ipureintro
    exact ⟨hL, HS, Hn⟩
  · iunfold kubeRec
    iexact Hr

/-- **A read's snapshot**, after a lower bound `F0` of the log. -/
theorem kubeW_snap (γ : KubeNames) (F0 : List Nat) (v : List EtcdKv) :
    kubeW (GF := GF) γ v ∗ monoListLbOwn γ.log F0 ⊢ kubeW γ v ∗ kubeSnap γ F0 v := by
  iintro ⟨HW, #Hl0⟩
  iunfold kubeW at HW
  icases HW with ⟨%es, %F, %st, %tl, %sl, Hes, HF, Htk, Htl, Hsls, %H⟩
  ihave %Hp := mono_list_auth_lb_valid γ.log 1 F F0 $$ HF Hl0
  ihave #Hl1 := monoListLbOwn_get γ.es 1 es $$ Hes
  ihave #Hl2 := monoListLbOwn_get γ.log 1 F $$ HF
  isplitl
  · iunfold kubeW
    iexists es, F, st, tl, sl
    iframe Hes HF Htk Htl Hsls
    ipureintro; exact H
  · iunfold kubeSnap
    iexists es, F
    iframe Hl1 Hl2
    ipureintro
    exact ⟨Hp.2, H.1.lt, H.2.1, H.1.sum_le⟩

/-- **The recorded numbers are small**, and every applied request is in the log. -/
theorem kubeW_rec (γ : KubeNames) (v : List EtcdKv) (tl : KTally) :
    kubeW (GF := GF) γ v ∗ kubeRec γ tl ⊢ kubeW γ v ∗ kubeRec γ tl ∗ ∃ F0 : List Nat, monoListLbOwn γ.log F0 ∗
      ⌜(∀ i ∈ tl.2.2.2.2, i ∈ F0) ∧ tl.1 ≤ 25600 ∧ tl.2.1 ≤ 25600 ∧ tl.2.2.1 ≤ 25600 ∧ tl.2.2.2.1 ≤ 25600⌝ := by
  iintro ⟨HW, Hr⟩
  iunfold kubeW at HW
  icases HW with ⟨%es, %F, %st, %tl', %sl, Hes, HF, Htk, Htl, Hsls, %H⟩
  iunfold kubeRec at Hr
  ihave %He := ghostVar_agree γ.tl tl' _ tl _ $$ Htl Hr
  subst He
  ihave #Hl := monoListLbOwn_get γ.log 1 F $$ HF
  isplitl [Hes HF Htk Htl Hsls]
  · iunfold kubeW
    iexists es, F, st, tl', sl
    iframe Hes HF Htk Htl Hsls
    ipureintro; exact H
  iunfold kubeRec
  iframe Hr
  iexists F
  iframe Hl
  ipureintro
  exact ⟨H.1.oks, H.1.small⟩

/-- **`kubeCheck`'s bounds**: with every client's half at no request in flight, a read made after `F0`, which holds
every applied request, saw a sum within what the clients recorded. -/
theorem kubeW_bounds (γ : KubeNames) (v u : List EtcdKv) (tl : KTally) (F0 : List Nat) (n : Nat → Nat)
    (h0 : ∀ i ∈ tl.2.2.2.2, i ∈ F0) :
    kubeW (GF := GF) γ v ∗ kubeRec γ tl ∗ ([∗list] c ∈ List.range 4, kubeSlot γ c (n c, none)) ∗ kubeSnap γ F0 u ⊢
      ⌜(tl.1 : Int) - tl.2.2.1 - tl.2.2.2.1 ≤ kubeSum u ∧ kubeSum u ≤ (tl.1 : Int) + tl.2.1 - tl.2.2.1⌝ := by
  iintro ⟨HW, Hr, Hs, #Hsn⟩
  iunfold kubeW at HW
  icases HW with ⟨%es, %F, %st, %tl', %sl, Hes, HF, -, Htl, Hsls, %H⟩
  iunfold kubeRec at Hr
  ihave %He := ghostVar_agree γ.tl tl' _ tl _ $$ Htl Hr
  subst He
  iunfold kubeSnap at Hsn
  icases Hsn with ⟨%es1, %F1, #Hl1, #Hl2, %Hs1⟩
  ihave %Hp1 := mono_list_auth_lb_valid γ.es 1 es es1 $$ Hes Hl1
  ihave %Hp2 := mono_list_auth_lb_valid γ.log 1 F F1 $$ HF Hl2
  ihave %Hn : ⌜∀ c < 4, (sl c).2 = none⌝ $$ [Hsls Hs]
  · simp only [show List.range 4 = [0, 1, 2, 3] from rfl]
    icases Hs with ⟨H0, H1, H2, H3, -⟩
    ihave ⟨Hsls, %h0⟩ := kubeSlots_agree γ sl 0 (n 0, none) $$ [Hsls H0]
    · iframe
    ihave ⟨Hsls, %h1⟩ := kubeSlots_agree γ sl 1 (n 1, none) $$ [Hsls H1]
    · iframe
    ihave ⟨Hsls, %h2⟩ := kubeSlots_agree γ sl 2 (n 2, none) $$ [Hsls H2]
    · iframe
    ihave ⟨Hsls, %h3⟩ := kubeSlots_agree γ sl 3 (n 3, none) $$ [Hsls H3]
    · iframe
    ipureintro
    intro c hc
    match c, hc with
    | 0, _ => rw [h0]
    | 1, _ => rw [h1]
    | 2, _ => rw [h2]
    | 3, _ => rw [h3]
  ipureintro
  have hb := H.1.bounds Hn Hp2.2 fun i hi => Hs1.1.subset (h0 i hi)
  have e : kubeSum u = logSum (dOf es) F1 := by
    rw [Hs1.2.2.1.1]
    exact logSum_congr fun i hi => (dOf_prefix Hp1.2 (Hs1.2.1 i hi)).symm
  rw [e]; exact hb

end ghost

end etcd_dist_client
end EtcdGrove
end Perennial
