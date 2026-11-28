/-
Lean-first (no Rocq counterpart).
# k8s-dist K8-14: the list case of a store's call on the shared KV
`InvSteps.lean`'s makers (`list_maker`, `list_makerP`, `plainL_maker`, `plainL_makerP`) and `Apply`'s list case
(`listCall_take`, `listQ_pure` into `call.spec`'s premises), on the shared cluster.

**The members.** `examples/k8s/dist/store.go`'s `StoreNode` (API server machine `a`) makes its store over a
kubernetes client of its own, `newKubeClient(client.Rotate(eps, a))`: the cluster's endpoints, rotated, so every
API server's client talks to the one cluster (`dist.go`: the API servers are clients of the one etcd-dist
cluster, which the compactor workload shares). Every endpoint serves a member of the cluster view `Γ`, whose KV
is the one `Γ.kv` (`etcd/dist/KVClientDist.lean`'s `kvClientAt`). So there is one share of `/registry/`
(`kvPfxHP Γ.kv regP γs okS γsh σ₀`) and one store invariant `kInvD … γsh …`, and the members a store's client
iterates over (its `c.K.kvs`) are each that share's KV: the makers take the share's handle for every member,
which `pfxHs_of_eq` gives from the one handle when every member is `Γ.kv`.
- `listD_maker`, `listD_makerP`, `plainLD_maker`, `plainLD_makerP`; `listD_pre` (`call.spec`'s `listPre`).
- `listQD_callPure`, `listQDP_pure`: `call.spec`'s two premises on `QL := listQD`, `PL := listP`.
- `lOut_sameL`, `listCommitOk_sameL`, `listCallD_take`, `listD_commit`: after the call, the list's continuation
  from the first page's post, given where the list commits (`listCommitOk`: in-process `Apply`'s prophecy).
- `listCommitOk_of_proph`, `listD_commit_proph`: `listCommitOk` from the prophecy `Serve` (as `Apply`) resolves
  with the output's error kind, and the continuation with it.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreList
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Calls

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode k8s k8s_etcd3
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj item)
open go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts] [GooseSemantics]

/-- A list's answer reads a state only up to its leases. -/
theorem lOut_sameL (x : Input) {σc σ : KVState} (hs : SameL σc σ) : lOut x σc = lOut x σ := by
  obtain ⟨er, ea⟩ := at_congr hs.1 hs.2.1 hs.2.2
  simp only [lOut, KVState.store, er, ea]

theorem listCommitOk_sameL (x : Input) (tl : Bool) (R : w64) {σc σ : KVState} (hs : SameL σc σ) :
    listCommitOk x tl R σ → listCommitOk x tl R σc := by
  unfold listCommitOk
  rw [lOut_sameL x hs, (at_congr hs.1 hs.2.1 hs.2.2).1]
  exact id

end pure

section defs

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **Every member of a client of the one cluster holds the one share's handle** (see the file header). -/
theorem pfxHs_of_eq (γk : KVNames) (ms : List KVNames) (γs γsh : GName) (okS : mvcc.Change → Prop)
    (σ₀ : KVState) (h : ∀ sv ∈ ms, sv = γk) :
    □ etcd_dist.kvPfxHP (GF := GF) γk regP γs okS γsh σ₀ ⊢
      [∗list] sv ∈ ms, etcd_dist.kvPfxHP sv regP γs okS γsh σ₀ := by
  apply BigSepL.bigSepL_intro
  intro k sv hk
  rw [h sv (List.mem_of_getElem? hk)]
  iintro #H
  iexact H

/-- **The maker of a list's first page's updates, on the shared KV** (`list_maker`). -/
theorem listD_maker (γ : KNames) (c : StoreCfg GF DObj) (hc : CfgD c) (g0 : HSt) (ms : List KVNames)
    (γs γsh : GName) (okS : mvcc.Change → Prop) (σ₀ : KVState) (l0 : List (List mvcc.Change))
    (γc γt γp : GName) (x : Input) (tl : Bool) (hx : InOk x) (hk4 : x.Kind' = W64 4)
    (Φ : val → IProp GF) :
    □ ([∗list] sv ∈ ms, etcd_dist.kvPfxHP sv regP γs okS γsh σ₀) ∗ kInvD γ c g0 γs γsh σ₀ ∗
      monoListLbOwn γsh l0 ∗ listCallD γ g0 γc γt γp x tl Φ ∗
      dghostVar γp (DFrac.own 1) (none : Option w64) ⊢
      (iprop(∀ R : w64, |==> □ [∧list] sv ∈ ms,
        ⌜listQD c γ γc x tl R = fun _ => iprop(True)⌝ ∨ kvReadAu sv (listQD c γ γc x tl R)) :
        IProp GF) := by
  iintro ⟨#Hpfx, #Hinv, #Hl0, #Hc, Hp⟩ %R
  imod dghostVar_update (some R) γp none $$ Hp with Hp
  imod dghostVar_persist γp 1 _ $$ Hp with #Hp
  imodintro
  imodintro
  refine BigAndL.bigAndL_intro (PROP := IProp GF) fun j sv hj => ?_
  have hsv : sv ∈ ms := List.mem_of_getElem? hj
  iintro ⟨⟨⟨⟨#Hpfx, #Hinv⟩, #Hl0⟩, #Hc⟩, #Hp⟩
  iright
  ihave #Hsv := (BigSepL.bigSepL_mem
    (Φ := fun sv : KVNames => etcd_dist.kvPfxHP (GF := GF) sv regP γs okS γsh σ₀) hsv) $$ Hpfx
  iapply listD_read_au γ c hc g0 sv γs γsh okS σ₀ l0 γc γt γp x tl hx hk4 R Φ
  isplitr
  · iexact Hsv
  isplitr
  · iexact Hinv
  isplitr
  · iexact Hl0
  isplitr
  · iexact Hc
  iexact Hp

/-- **The maker of a list's later pages' updates, on the shared KV** (`list_makerP`), from the first page's
post: its caught-up state `σc`, in the revisions' map. -/
theorem listD_makerP (γ : KNames) (c : StoreCfg GF DObj) (hc : CfgD c) (g0 : HSt) (ms : List KVNames)
    (γs γsh : GName) (okS : mvcc.Change → Prop) (σ₀ : KVState) (l0 : List (List mvcc.Change))
    (γc : GName) (x : Input) (tl : Bool) :
    □ ([∗list] sv ∈ ms, etcd_dist.kvPfxHP sv regP γs okS γsh σ₀) ∗ kInvD γ c g0 γs γsh σ₀ ∗
      monoListLbOwn γsh l0 ⊢
      (iprop(□ ∀ (R : w64) (σ : KVState), □ listQD c γ γc x tl R σ -∗
        |==> □ [∧list] sv ∈ ms, ⌜listP (GF := GF) σ = fun _ => iprop(True)⌝ ∨
          kvReadAu sv (listP σ)) :
        IProp GF) := by
  iintro ⟨#Hpfx, #Hinv, #Hl0⟩
  imodintro
  iintro %R %σ #HQ
  iunfold listQD at HQ
  icases HQ with ⟨%σc, %hs, -, #Hel, -⟩
  imodintro
  imodintro
  refine BigAndL.bigAndL_intro (PROP := IProp GF) fun j sv hj => ?_
  have hsv : sv ∈ ms := List.mem_of_getElem? hj
  iintro ⟨⟨⟨#Hpfx, #Hinv⟩, #Hl0⟩, #Hel⟩
  iright
  ihave #Hsv := (BigSepL.bigSepL_mem
    (Φ := fun sv : KVNames => etcd_dist.kvPfxHP (GF := GF) sv regP γs okS γsh σ₀) hsv) $$ Hpfx
  iapply listD_later_au γ c hc g0 sv γs γsh okS σ₀ l0 σc σ hs
  isplitr
  · iexact Hsv
  isplitr
  · iexact Hinv
  isplitr
  · iexact Hl0
  iexact Hel

/-- **The maker of a list's plain first page's updates, on the shared KV** (`plainL_maker`). -/
theorem plainLD_maker (γ : KNames) (c : StoreCfg GF DObj) (hc : CfgD c) (g0 : HSt) (ms : List KVNames)
    (γs γsh : GName) (okS : mvcc.Change → Prop) (σ₀ : KVState) (l0 : List (List mvcc.Change)) :
    □ ([∗list] sv ∈ ms, etcd_dist.kvPfxHP sv regP γs okS γsh σ₀) ∗ kInvD γ c g0 γs γsh σ₀ ∗
      monoListLbOwn γsh l0 ⊢
      (iprop(∀ _R : w64, |==> □ [∧list] sv ∈ ms,
        ⌜plainLD c γ = fun _ => iprop(True)⌝ ∨ kvReadAu sv (plainLD c γ)) : IProp GF) := by
  iintro ⟨#Hpfx, #Hinv, #Hl0⟩ %R
  imodintro
  imodintro
  refine BigAndL.bigAndL_intro (PROP := IProp GF) fun j sv hj => ?_
  have hsv : sv ∈ ms := List.mem_of_getElem? hj
  iintro ⟨⟨#Hpfx, #Hinv⟩, #Hl0⟩
  iright
  ihave #Hsv := (BigSepL.bigSepL_mem
    (Φ := fun sv : KVNames => etcd_dist.kvPfxHP (GF := GF) sv regP γs okS γsh σ₀) hsv) $$ Hpfx
  iapply plainLD_read_au γ c hc g0 sv γs γsh okS σ₀ l0
  isplitr
  · iexact Hsv
  isplitr
  · iexact Hinv
  iexact Hl0

/-- **The maker of a plain list's later pages' updates, on the shared KV** (`plainL_makerP`). -/
theorem plainLD_makerP (γ : KNames) (c : StoreCfg GF DObj) (hc : CfgD c) (g0 : HSt) (ms : List KVNames)
    (γs γsh : GName) (okS : mvcc.Change → Prop) (σ₀ : KVState) (l0 : List (List mvcc.Change)) :
    □ ([∗list] sv ∈ ms, etcd_dist.kvPfxHP sv regP γs okS γsh σ₀) ∗ kInvD γ c g0 γs γsh σ₀ ∗
      monoListLbOwn γsh l0 ⊢
      (iprop(□ ∀ (_R : w64) (σ : KVState), □ plainLD c γ σ -∗
        |==> □ [∧list] sv ∈ ms, ⌜listP (GF := GF) σ = fun _ => iprop(True)⌝ ∨
          kvReadAu sv (listP σ)) :
        IProp GF) := by
  iintro ⟨#Hpfx, #Hinv, #Hl0⟩
  imodintro
  iintro %R %σ #HQ
  iunfold plainLD at HQ
  icases HQ with ⟨%σc, %hs, -, #Hel⟩
  imodintro
  imodintro
  refine BigAndL.bigAndL_intro (PROP := IProp GF) fun j sv hj => ?_
  have hsv : sv ∈ ms := List.mem_of_getElem? hj
  iintro ⟨⟨⟨#Hpfx, #Hinv⟩, #Hl0⟩, #Hel⟩
  iright
  ihave #Hsv := (BigSepL.bigSepL_mem
    (Φ := fun sv : KVNames => etcd_dist.kvPfxHP (GF := GF) sv regP γs okS γsh σ₀) hsv) $$ Hpfx
  iapply listD_later_au γ c hc g0 sv γs γsh okS σ₀ l0 σc σ hs
  isplitr
  · iexact Hsv
  isplitr
  · iexact Hinv
  isplitr
  · iexact Hl0
  iexact Hel

/-- **A list's `call.spec` precondition, on the shared KV**: `listPre` at `QL := listQD`, `PL := listP`, for
the store's members `c.K.kvs`. -/
theorem listD_pre (γ : KNames) (c : StoreCfg GF DObj) (hc : CfgD c) (g0 : HSt)
    (γs γsh : GName) (okS : mvcc.Change → Prop) (σ₀ : KVState) (l0 : List (List mvcc.Change))
    (γc γt γp : GName) (x : Input) (tl : Bool) (hx : InOk x) (hk4 : x.Kind' = W64 4)
    (Φ : val → IProp GF) :
    □ ([∗list] sv ∈ c.K.kvs, etcd_dist.kvPfxHP sv regP γs okS γsh σ₀) ∗ kInvD γ c g0 γs γsh σ₀ ∗
      monoListLbOwn γsh l0 ∗ listCallD γ g0 γc γt γp x tl Φ ∗
      dghostVar γp (DFrac.own 1) (none : Option w64) ⊢
      listPre c (listQD c γ γc x tl) listP := by
  iintro ⟨#Hpfx, #Hinv, #Hl0, #Hc, Hp⟩
  iunfold listPre
  isplitl [Hp]
  · iapply listD_maker γ c hc g0 c.K.kvs γs γsh okS σ₀ l0 γc γt γp x tl hx hk4 Φ
    isplitr
    · imodintro; iexact Hpfx
    isplitr
    · iexact Hinv
    isplitr
    · iexact Hl0
    isplitr
    · iexact Hc
    iexact Hp
  · iapply listD_makerP γ c hc g0 c.K.kvs γs γsh okS σ₀ l0 γc x tl
    isplitr
    · imodintro; iexact Hpfx
    isplitr
    · iexact Hinv
    iexact Hl0

/-- `call.spec`'s first premise on a list's post, at `QL := listQD`. -/
theorem listQD_callPure (c : StoreCfg GF DObj) (γ : KNames) (γc : GName) (x : Input) (tl : Bool)
    (R : w64) (σ : KVState) :
    listQD (GF := GF) c γ γc x tl R σ ⊢ ⌜kvWf c σ ∧ kvWfHist c σ ∧ kvKeysShortP regP σ ∧ valsOkP σ⌝ :=
  (listQD_pure c γ γc x tl R σ).trans (by
    iintro %h; ipureintro; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩)

/-- `call.spec`'s second premise, at `QL := listQD`, `PL := listP` (`listQP_pure`). -/
theorem listQDP_pure (c : StoreCfg GF DObj) (γ : KNames) (γc : GName) (x : Input) (tl : Bool)
    (R : w64) (σ σ' : KVState) :
    listQD (GF := GF) c γ γc x tl R σ ∗ listP σ σ' ⊢ ⌜kvSameHist σ σ' ∧ σ.rev ≤ σ'.rev⌝ := by
  unfold listP
  iintro ⟨-, %H⟩
  ipureintro; exact H

/-- The same at `QL := plainLD` (`plainLP_pure`). -/
theorem plainLDP_pure (c : StoreCfg GF DObj) (γ : KNames) (σ σ' : KVState) :
    plainLD (GF := GF) c γ σ ∗ listP σ σ' ⊢ ⌜kvSameHist σ σ' ∧ σ.rev ≤ σ'.rev⌝ := by
  unfold listP
  iintro ⟨-, %H⟩
  ipureintro; exact H

/-- **The store takes a list's continuation** after the reply (`listCall_take`). -/
theorem listCallD_take (γ : KNames) (g0 : HSt) (γc γt γp : GName) (x : Input) (tl : Bool)
    (Φ : val → IProp GF) (σ : KVState) :
    listCallD γ g0 γc γt γp x tl Φ ∗ dghostVar γc DFrac.discard (some σ) ∗
      dghostVar γt (DFrac.own 1) () ∗ £ 1 ⊢
      |={⊤}=> contAt g0 x (lOut x σ) Φ := by
  iintro ⟨#Hc, #Hv, Htok, Hlc⟩
  unfold listCallD
  iinv Hc with Hci Hclosec
  icases Hci with (⟨-, -, >Hγc⟩ | ⟨%σ', %R', >#Hv', >#Hp', >%Hrev', >#HL, Hrest⟩)
  · ihave %Hbad := dghostVar_valid_2 γc _ _ _ _ $$ Hv Hγc
    exfalso
    cases Hbad.2
  · ihave %Hvv := dghostVar_agree γc _ _ _ _ $$ Hv Hv'
    simp only [Option.some.injEq] at Hvv
    subst Hvv
    imod lc_fupd_elim_later $$ Hlc Hrest with Hrest
    icases Hrest with (HΦ | Htok')
    · imod Hclosec $$ [Htok] with -
      · inext
        iright
        iexists σ, R'
        iframe Hv Hp' HL
        isplitr
        · ipureintro; exact Hrev'
        iright
        iexact Htok
      imodintro
      iexact HΦ
    · iexfalso
      iapply tok_excl γt
      iframe Htok Htok'

/-- **A list's continuation from the call's post, on the shared KV** (`Apply`'s list case after `call`): the
first page's post at the answer's state `σ` and revision `R`, where the list commits (`listCommitOk`, from the
caller's prophecy), give the continuation at `σ`'s answer. -/
theorem listD_commit (c : StoreCfg GF DObj) (γ : KNames) (g0 : HSt) (γc γt γp : GName) (x : Input)
    (tl : Bool) (Φ : val → IProp GF) (R : w64) (σ : KVState) (hcm : listCommitOk x tl R σ) :
    listCallD γ g0 γc γt γp x tl Φ ∗ □ listQD c γ γc x tl R σ ∗ dghostVar γt (DFrac.own 1) () ∗ £ 1 ⊢
      |={⊤}=> contAt g0 x (lOut x σ) Φ := by
  iintro ⟨#Hc, #HQ, Htok, Hlc⟩
  iunfold listQD at HQ
  icases HQ with ⟨%σc, %hs, -, -, #Hbit⟩
  ihave ⟨%σ0, #Hv, %Hs0⟩ := Hbit $$ %(listCommitOk_sameL x tl R hs hcm)
  have he : lOut x σ = lOut x σ0 := by rw [Hs0, lOut_sameL x hs]
  rw [he]
  iapply listCallD_take γ g0 γc γt γp x tl Φ σ0
  iframe Htok Hlc
  isplitr
  · iexact Hc
  iexact Hv

/-- **Where a list commits, from the prophecy** (`Apply`'s and `Serve`'s list arm): the prophecy's first
resolution is the output's error kind, so `tl` (the prophecy says `ETooLarge`) is `y.Err' = 6`; `call`'s list
post (the first page's answer at `σ`, and `ETooLarge` or the revision `R` the update was made for) then gives
`listCommitOk`. -/
theorem listCommitOk_of_proph (x : Input) (σ : KVState) (y : Output) (R : w64) (hx : InOk x)
    (h4 : x.Kind' = W64 4) (hy : plainOut y = lOut x σ) (hR : plainOut y = tooLargeL ∨ R = W64 (σ.rev : Int))
    (hrev : σ.rev = uint.nat (W64 (σ.rev : Int))) :
    listCommitOk x (decide (y.Err' = W64 6)) R σ := by
  unfold listCommitOk
  by_cases h6 : y.Err' = W64 6
  · simp only [h6, _root_.decide_true, ↓reduceIte]
    exact lOut_tooLarge x σ hx h4 (by rw [← hy]; exact h6)
  · simp only [h6, decide_false, Bool.false_eq_true, ↓reduceIte]
    rcases hR with h | h
    · exact absurd (by rw [show y.Err' = (plainOut y).Err' from rfl, h]; rfl) h6
    · rw [h]; exact hrev

/-- `listD_commit` with `listCommitOk` from the prophecy (`listCommitOk_of_proph`): `Serve`'s list arm after
`call` and its three resolutions, whose first is the output's error kind (`tl`). -/
theorem listD_commit_proph (c : StoreCfg GF DObj) (γ : KNames) (g0 : HSt) (γc γt γp : GName) (x : Input)
    (Φ : val → IProp GF) (R : w64) (σ : KVState) (y : Output) (hx : InOk x) (h4 : x.Kind' = W64 4)
    (hy : plainOut y = lOut x σ) (hR : plainOut y = tooLargeL ∨ R = W64 (σ.rev : Int))
    (hrev : σ.rev = uint.nat (W64 (σ.rev : Int))) :
    listCallD γ g0 γc γt γp x (decide (y.Err' = W64 6)) Φ ∗
      □ listQD c γ γc x (decide (y.Err' = W64 6)) R σ ∗ dghostVar γt (DFrac.own 1) () ∗ £ 1 ⊢
      |={⊤}=> contAt g0 x (lOut x σ) Φ :=
  listD_commit c γ g0 γc γt γp x _ Φ R σ (listCommitOk_of_proph x σ y R hx h4 hy hR hrev)

end defs

end k8s_dist
end EtcdGrove
end Perennial
