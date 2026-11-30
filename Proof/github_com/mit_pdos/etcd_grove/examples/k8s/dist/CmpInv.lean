/-
Lean-first (no Rocq counterpart).

# k8s-dist K11-1: the compactor invariant over the `compact_rev_key` prefix share

`notes/k8s-dist-k11.md` (design: K11-0, `DESIGN-K11-0.md` §1). On the shared cluster, etcd's KV state is the share's
(`etcd_dist.kvPfxInvP`); the compactors own the prefix `cmpP` (the key `compact_rev_key` itself) under the
discipline `okC` (only puts of the key), and keep the in-process invariant's protocol (`k8s_compactor.cinv`'s
`keyOk`/`histOk`) over the owner's ghost value of the prefix (`v = pfxVH cmpP σ`) instead of the state:

- `keyValueV`, `KeyHistV`: the key's value and history read off the prefix's view (`keyValue_view`,
  `keyHist_of_V`: they give the in-process `keyValue`/`KeyHist` of the state);
- `cinvD`: the owner's invariant (`kvClientN.@"k8scmp"`), `Wc`: what it keeps besides the view's half;
- `casAuD`, `casOk_of_cinvD`: a round's transaction, through `kvPfxP_au1H` (the contract `k8s.casOk`);
- `keyReadOk_of_cinvD`: the watch loop's read update, through `kvPfxP_readAuH`.

The in-process counter of the revision and `OneChange` go (K11-0 §1.1).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Aus
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVPfxHist

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver k8s
open k8s_compactor etcd_dist mvcc linkv

section pure
variable [GooseExts]

/-- **The compactors' prefix**: the key itself. -/
def cmpP : GoString := compactRevKey

/-- **The compactors' discipline**: under `cmpP`, only puts of the key. -/
def okC (ch : mvcc.Change) : Prop := ∃ val l, ch = .put compactRevKey val l

/-- **The key's value in a view.** -/
def keyValueV (vw : List EtcdKv) : Option GoString :=
  ((vw.filter fun x => decide (x.key = compactRevKey)).head?).map EtcdKv.value

/-- **The key's value and puts in a prefix's ghost value hold `FormatInt c` of some `c ∈ C`.** -/
def KeyHistV (v : PfxV) (C : List w64) : Prop :=
  (∀ s, keyValueV v.1 = some s → ∃ c ∈ C, s = fmtInt c (W64 10)) ∧
  (∀ rc ∈ v.2, ∀ ch ∈ rc.2, ∀ val l, ch = .put compactRevKey val l → ∃ c ∈ C, val = fmtInt c (W64 10))

theorem keyValue_view (σ : KVState) : keyValue σ compactRevKey = keyValueV (pfxView cmpP σ) := by
  unfold keyValue keyValueV pfxView cmpP
  rw [List.filter_filter]
  congr 3
  funext x
  by_cases h : x.key = compactRevKey
  · simp [h]
  · simp [h]

theorem keyValue_viewH (σ : KVState) :
    keyValue σ compactRevKey = keyValueV (pfxVH cmpP σ).1 := keyValue_view σ

theorem KeyHistV.mono {v : PfxV} {C C' : List w64} (h : KeyHistV v C) (hs : C ⊆ C') :
    KeyHistV v C' :=
  ⟨fun s hs' => let ⟨c, hc, he⟩ := h.1 s hs'; ⟨c, hs hc, he⟩,
   fun rc hrc ch hch val l he => let ⟨c, hc, he'⟩ := h.2 rc hrc ch hch val l he; ⟨c, hs hc, he'⟩⟩

/-- A change under `p` of one of `l`'s revisions is in one of `chsFrom`'s entries. -/
theorem mem_chsFrom {p : GoString} {c : mvcc.Change} (hc : p <+: c.key) :
    ∀ (n : Nat) (l : List (List mvcc.Change)) (cs : List mvcc.Change), cs ∈ l → c ∈ cs →
      ∃ rc ∈ chsFrom p n l, c ∈ rc.2
  | _, [], _, h, _ => by cases h
  | n, cs' :: l, cs, h, hm => by
    rcases List.mem_cons.1 h with rfl | h
    · have hp : c ∈ pfxOf p cs := List.mem_filter.2 ⟨hm, by simpa using hc⟩
      have hne : pfxOf p cs ≠ [] := List.ne_nil_of_mem hp
      exact ⟨(n + 1, pfxOf p cs), by simp [chsFrom, hne], hp⟩
    · obtain ⟨rc, hrc, hc'⟩ := mem_chsFrom hc (n + 1) l cs h hm
      exact ⟨rc, by simp [chsFrom, hrc], hc'⟩

/-- A change of a revision is one of the state's changes'. -/
theorem mem_changesAt {σ : KVState} {r : Nat} {c : mvcc.Change} (h : c ∈ σ.changesAt r) :
    ∃ cs ∈ σ.changes, c ∈ cs := by
  unfold KVState.changesAt at h
  split at h
  · simp at h
  · cases hx : σ.changes[r - σ.compacted - 1]? with
    | none => rw [hx] at h; simp at h
    | some cs => rw [hx] at h; exact ⟨cs, List.mem_of_getElem? hx, h⟩

/-- **The prefix's ghost value gives the key's history in the state** (the design's `keyHist_of_V`; the paper
proof is in `notes/k8s-dist-k11.md`). -/
theorem keyHist_of_V {σ : KVState} {C : List w64} (hok : PfxChOk cmpP okC σ.changes)
    (h : KeyHistV (pfxVH cmpP σ) C) : KeyHist σ C := by
  refine ⟨fun v hv => h.1 v (by show keyValueV (pfxView cmpP σ) = _; rw [← keyValue_view]; exact hv), ?_⟩
  intro r ev _ hev hk
  unfold KVState.revEvents at hev
  obtain ⟨c, hcm, hkey, hval⟩ := evsOfRevM_mem (KVStore.kvs_sorted _) hev
  obtain ⟨cs, hcs, hccs⟩ := mem_changesAt hcm
  have hpc : cmpP <+: c.key := by rw [← hkey, hk]; exact List.prefix_refl _
  obtain ⟨val, l, rfl⟩ := hok cs hcs _ hccs hpc
  obtain ⟨rc, hrc, hcrc⟩ := mem_chsFrom hpc σ.compacted σ.changes cs hcs hccs
  obtain ⟨x, hx, hxv⟩ := h.2 rc hrc _ hcrc val l rfl
  exact ⟨x, hx, by rw [hval _ _ _ rfl]; exact hxv⟩

/-- **A round keeps `KeyHistV`, with its revision added.** -/
theorem KeyHistV_cas {σ : KVState} {C : List w64} (ev rev : w64) (h : KeyHistV (pfxVH cmpP σ) C) :
    KeyHistV (pfxVH cmpP (kvOpStep (.txn (casTxn ev rev)) σ)) (rev :: C) := by
  have hC : C ⊆ rev :: C := List.subset_cons_self _ _
  cases hw : casWins ev rev σ
  · rw [casTxn_lose_same ev rev σ hw]; exact h.mono hC
  refine ⟨fun s hs => ?_, ?_⟩
  · have hs' : keyValueV (pfxView cmpP (kvOpStep (.txn (casTxn ev rev)) σ)) = some s := hs
    rw [← keyValue_view, casTxn_win_value ev rev σ hw] at hs'
    cases hs'
    exact ⟨rev, List.mem_cons_self .., rfl⟩
  · rcases kvOpStep_cas_win ev rev σ hw with he | he
    · rw [he]; exact (h.mono hC).2
    · rw [he]
      intro rc hrc ch hch val l hche
      simp only [pfxVH, pfxChs, KVState.commit, List.cons_ne_nil, ↓reduceIte, chsFrom_append,
        List.mem_append] at hrc
      rcases hrc with hrc | hrc
      · obtain ⟨c, hc, he'⟩ := h.2 rc hrc ch hch val l hche
        exact ⟨c, hC hc, he'⟩
      · simp only [chsFrom, List.append_nil] at hrc
        split at hrc
        · cases hrc
        · rw [List.mem_singleton] at hrc
          subst hrc
          have hm := (List.mem_filter.1 hch).1
          rw [List.mem_singleton, hche] at hm
          cases hm
          exact ⟨rev, List.mem_cons_self .., rfl⟩

/-- A round's transaction changes only the key. -/
theorem pfxLocal_cas (ev rev : w64) : PfxLocal cmpP (kvOpStep (.txn (casTxn ev rev))) := by
  apply pfxLocal_txn
  intro σ c hc
  have hcase : (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (casTxn ev rev)).2.1 = [] ∨
      (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (casTxn ev rev)).2.1 =
        [.put compactRevKey (fmtInt rev (W64 10)) (W64 0)] := by
    unfold txn.srvRunTxn
    cases hok : txn.txnOk σ.kvs (casTxn ev rev)
    · left; rw [txnOf_branch]; simp [tOpOf, txn.srvOps, txn.srvOp]
    · right; rw [txnOf_branch]; simp [tOpOf, txn.srvOps, txn.srvOp]
  rcases hcase with h | h <;> rw [h] at hc
  · cases hc
  · rw [List.mem_singleton] at hc; subst hc; exact List.prefix_refl _

/-- A round's new changes keep the discipline. -/
theorem cas_new_okC (ev rev : w64) (σ : KVState) (new : List (List mvcc.Change))
    (he : (kvOpStep (.txn (casTxn ev rev)) σ).changes = σ.changes ++ new) :
    ∀ cs ∈ new, ∀ c ∈ cs, okC c := by
  have key : new = [] ∨ new = [[.put compactRevKey (fmtInt rev (W64 10)) (W64 0)]] := by
    cases hw : casWins ev rev σ
    · rw [casTxn_lose_same ev rev σ hw] at he; left; simpa using he
    · rcases kvOpStep_cas_win ev rev σ hw with h | h <;> rw [h] at he
      · left; simpa using he
      · right; simp [KVState.commit] at he; exact he.symm
  rcases key with rfl | rfl
  · simp
  · intro cs hcs c hc
    rw [List.mem_singleton] at hcs; subst hcs
    rw [List.mem_singleton] at hc; subst hc
    exact ⟨_, _, rfl⟩

end pure

/-- **The compactors' ghost names on the shared cluster**: the flag, the prefix's ghost variable (the owner's half,
from `kvPfxP_alloc`), the history and the start. -/
structure CNamesD where
  seen : GName
  γc : GName
  γh : GName
  σ₀ : KVState

/-- The owner's invariant's name (the store's and the writer's differ). -/
abbrev cmpS : String := "k8scmp"

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The key was written** (persistent): the compactors' `Seen`. -/
def seenOkD (γ : CNamesD) : IProp GF := dghostVar γ.seen .discard true

instance seenOkD_persistent (γ : CNamesD) : Persistent (seenOkD (GF := GF) γ) := by
  unfold seenOkD; infer_instance

/-- **The key's protocol over the view** (`keyOk`'s): absent with the flag unset, or written and holding
`FormatInt c` of a `c` that is `0` or reached. -/
def keyOkV (γk : KVNames) (γ : CNamesD) (vw : List EtcdKv) : IProp GF :=
  iprop((⌜keyValueV vw = none⌝ ∗ dghostVar γ.seen (.own 1) false) ∨
    (seenOkD γ ∗ ∃ c : w64, ⌜keyValueV vw = some (fmtInt c (W64 10))⌝ ∗ k8s.revOk γk c))

/-- **The key's history over the ghost value** (`histOk`'s, persistent). -/
def histOkV (γk : KVNames) (v : PfxV) : IProp GF :=
  iprop(∃ C : List w64, ⌜KeyHistV v C⌝ ∗ [∗list] c ∈ C, k8s.revOk γk c)

/-- **What the owner's invariant keeps besides the view's half.** -/
def Wc (γk : KVNames) (γ : CNamesD) (v : PfxV) : IProp GF :=
  iprop(keyOkV γk γ v.1 ∗ histOkV γk v)

instance Wc_timeless (γk : KVNames) (γ : CNamesD) (v : PfxV) : Timeless (Wc (GF := GF) γk γ v) := by
  unfold Wc keyOkV histOkV seenOkD k8s.revOk; infer_instance

instance histOkV_persistent (γk : KVNames) (v : PfxV) : Persistent (histOkV (GF := GF) γk v) := by
  unfold histOkV k8s.revOk; infer_instance

/-- **The compactors' invariant on the shared cluster** (persistent). -/
def cinvD (γk : KVNames) (γ : CNamesD) : IProp GF :=
  inv (client.kvClientN .@ cmpS) iprop(∃ v, ghostVar γ.γc (1 : Qp).half v ∗ Wc γk γ v)

/-- **What a compactor machine holds** (persistent): the prefix's share, the invariant, the start's history,
and the start's revision. -/
def cmpShare (γk : KVNames) (γ : CNamesD) : IProp GF :=
  iprop(kvPfxHP γk cmpP γ.γc okC γ.γh γ.σ₀ ∗ cinvD γk γ ∗ monoListLbOwn γ.γh γ.σ₀.changes ∗
    ⌜1 ≤ γ.σ₀.rev⌝)

instance cinvD_persistent (γk : KVNames) (γ : CNamesD) : Persistent (cinvD (GF := GF) γk γ) := by
  unfold cinvD; infer_instance

instance cmpShare_persistent (γk : KVNames) (γ : CNamesD) : Persistent (cmpShare (GF := GF) γk γ) := by
  unfold cmpShare; infer_instance

end defs

section aus
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A round's transaction at a member's KV names** (`casAu`'s, on the share). -/
theorem casAuD (γk γk' : KVNames) (hs : kvSame γk' γk) (γ : CNamesD) (ev rev : w64) :
    cmpShare (GF := GF) γk γ ∗ (⌜ev = W64 0⌝ ∨ seenOkD γ) ∗ k8s.revOk γk rev ∗ ⧗ 1 ⊢
      kvOpAu1 γk' (.txn (casTxn ev rev)) (casPost γk (seenOkD γ) (fun _ => iprop(True)) ev rev) := by
  have he : etcdKV (GF := GF) γk' = etcdKV γk := funext fun σ => (etcdKV_same γk γk' hs σ).symm
  iintro ⟨#Hsh, #Hev, #Hrev, Hr1⟩
  iunfold cmpShare at Hsh
  icases Hsh with ⟨#Hpfx, #Hinv, #Hlb, -⟩
  iunfold cinvD at Hinv
  unfold kvOpAu1 kvAu1
  rw [he]
  iapply (kvPfxP_au1H γk cmpP γ.γc okC γ.γh γ.σ₀ cmpS (by decide) (Wc γk γ) γ.σ₀.changes
    (kvOpStep (.txn (casTxn ev rev))) (pfxLocal_cas ev rev) (cas_new_okC ev rev)
    (etcd_authlease.kvOpStep_rev_le_succ _) _)
  isplitr
  · iexact Hpfx
  isplitr
  · iexact Hinv
  isplitr
  · iexact Hlb
  iframe Hr1
  iintro %σ %Hσ _ Hh HW
  iunfold Wc at HW
  icases HW with ⟨Hk, #Hh2⟩
  cases hw : casWins ev rev σ
  · -- lost: nothing changes, and the key is present
    rw [casTxn_lose_same ev rev σ hw]
    iunfold keyOkV at Hk
    icases Hk with (⟨%Hn, Hf⟩ | ⟨#Hs, %c, %Hc, #Hrc⟩)
    · iexfalso
      icases Hev with (%Hev0 | #Hs)
      · subst Hev0
        rw [← keyValue_viewH] at Hn
        rw [casWins_of_absent rev σ Hn] at hw
        cases hw
      · iunfold seenOkD at Hs
        ihave %Hag := dghostVar_agree _ _ _ _ _ $$ Hf Hs
        cases Hag
    · imodintro
      iframe Hh
      isplitr
      · iunfold Wc
        isplitr
        · iunfold keyOkV; iright; iframe Hs; iexists c; iframe Hrc; ipureintro; exact Hc
        iexact Hh2
      iunfold casPost
      iframe Hs
      rw [hw]
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexists c
      iframe Hrc
      ipureintro; rw [keyValue_viewH]; exact Hc
  · -- won: the key holds `FormatInt rev`, the flag set
    obtain ⟨-, -, new, hnew, -⟩ := (pfxLocal_cas ev rev).2 σ
    have hpre : σ.changes <+: (kvOpStep (.txn (casTxn ev rev)) σ).changes := ⟨new, hnew.symm⟩
    imod (monoListAuthOwn_update (GF := GF) _ hpre) $$ Hh with ⟨Hh, -⟩
    ihave Hseen : iprop(|==> seenOkD (GF := GF) γ) $$ [Hk]
    · iunfold keyOkV at Hk
      icases Hk with (⟨%Hn, Hf⟩ | ⟨#Hs, -⟩)
      · imod (dghostVar_update true γ.seen false) $$ Hf with Hf
        imod (dghostVar_persist γ.seen 1 true) $$ Hf with #Hf
        imodintro; iunfold seenOkD; iexact Hf
      · imodintro; iexact Hs
    imod Hseen with #Hs
    iunfold histOkV at Hh2
    icases Hh2 with ⟨%C, %HC, #Hc⟩
    imodintro
    iframe Hh
    isplitr
    · iunfold Wc
      isplitr
      · iunfold keyOkV; iright; iframe Hs; iexists rev; iframe Hrev
        ipureintro; rw [← keyValue_viewH]; exact casTxn_win_value ev rev σ hw
      iunfold histOkV
      iexists rev :: C
      isplitr
      · ipureintro; exact KeyHistV_cas ev rev HC
      iapply BigSepL.bigSepL_cons.2
      iframe #
    iunfold casPost
    iframe Hs
    rw [hw]
    simp only [↓reduceIte]
    itrivial

/-- **The compactors' contract on the shared cluster** (`casOk_of_cinv`'s). The round's receipt `⧗ 1` goes to
the share's update (`kvPfxP_au1H`, R-a), once per member's update of the conjunction. -/
theorem casOk_of_cinvD (ms : List KVNames) (γk : KVNames) (hs : ∀ x ∈ ms, kvSame x γk) (γ : CNamesD) :
    cmpShare (GF := GF) γk γ ⊢ casOk ms γk (seenOkD γ) (fun _ => iprop(True)) := by
  iintro #Hsh
  iunfold casOk
  iintro !> %ev %rev #Hev #Hrev Hr1
  iapply (BigAndL.bigAndL_intro (P := iprop(cmpShare (GF := GF) γk γ ∗ (⌜ev = W64 0⌝ ∨ seenOkD γ) ∗
      k8s.revOk γk rev ∗ ⧗ 1))
    (fun _ x hx => casAuD γk x (hs x (List.mem_of_getElem? hx)) γ ev rev))
  iframe #
  iexact Hr1

/-- `KeyHist` and the start's revision give the watch loop's read result (`histOk_keyHist`'s). -/
theorem keyHistOk_of (γk : KVNames) (σ : KVState) (C : List w64) (HK : KeyHist σ C) (H1 : 1 ≤ σ.rev) :
    ([∗list] c ∈ C, k8s.revOk (GF := GF) γk c) ⊢ k8s.keyHistOk γk (fun _ => iprop(True)) σ := by
  iintro #Hc
  unfold k8s.keyHistOk
  isplitr
  · ipureintro; exact H1
  isplitr
  · iintro !> %v %hv
    obtain ⟨c, hc, rfl⟩ := HK.1 v hv
    unfold k8s.keyValOk
    iexists c
    isplitr
    · ipureintro; rfl
    isplitr
    · itrivial
    iapply (BigSepL.bigSepL_mem (Φ := fun c => k8s.revOk (GF := GF) γk c) hc) $$ Hc
  · iintro !> %r %ev ⟨%hr, %hm, %hk⟩
    obtain ⟨c, hc, hv⟩ := HK.2 r ev hr hm hk
    unfold k8s.keyValOk
    iexists c
    isplitr
    · ipureintro; exact hv
    isplitr
    · itrivial
    iapply (BigSepL.bigSepL_mem (Φ := fun c => k8s.revOk (GF := GF) γk c) hc) $$ Hc

/-- **The watch loop's read update on the shared cluster** (`keyReadOk_of_cinv`'s). -/
theorem keyReadOk_of_cinvD (γk : KVNames) (γ : CNamesD) :
    cmpShare (GF := GF) γk γ ⊢ keyReadOk γk (fun _ => iprop(True)) := by
  iintro #Hsh
  iunfold cmpShare at Hsh
  icases Hsh with ⟨#Hpfx, #Hinv, #Hlb, %H1⟩
  iunfold cinvD at Hinv
  unfold keyReadOk
  iapply (kvPfxP_readAuH γk cmpP γ.γc okC γ.γh γ.σ₀ cmpS (by decide) (Wc γk γ) γ.σ₀.changes _)
  isplitr
  · iexact Hpfx
  isplitr
  · iexact Hinv
  isplitr
  · iexact Hlb
  iintro !> %σ %Hσ Hh HW
  iunfold Wc at HW
  icases HW with ⟨Hk, #Hh2⟩
  iunfold histOkV at Hh2
  icases Hh2 with ⟨%C, %HC, #Hc⟩
  have HK := keyHist_of_V Hσ.2.2.1 HC
  have Hr : 1 ≤ σ.rev := Nat.le_trans H1 Hσ.2.1.rev_le
  ihave #HQ := keyHistOk_of γk σ C HK Hr $$ Hc
  imodintro
  iframe Hh
  isplitl
  · iunfold Wc; iframe Hk; iunfold histOkV; iexists C; iframe Hc; ipureintro; exact HC
  iexact HQ

/-- **`apiserver`'s read update on the shared cluster** (`readAu_check`'s): at a lower bound `l` of the history
reaching `n`, the read state meets `checkQ` at `n`. -/
theorem readAu_checkD (γk : KVNames) (γ : CNamesD) (n : Nat) (l : List (List mvcc.Change))
    (hl : n ≤ γ.σ₀.compacted + l.length) :
    cmpShare (GF := GF) γk γ ∗ monoListLbOwn γ.γh l ⊢ kvReadAu γk (checkQ γk n) := by
  iintro ⟨#Hsh, #Hl⟩
  iunfold cmpShare at Hsh
  icases Hsh with ⟨#Hpfx, #Hinv, -, -⟩
  iunfold cinvD at Hinv
  iapply (kvPfxP_readAuH γk cmpP γ.γc okC γ.γh γ.σ₀ cmpS (by decide) (Wc γk γ) l _)
  isplitr
  · iexact Hpfx
  isplitr
  · iexact Hinv
  isplitr
  · iexact Hl
  iintro !> %σ %Hσ Hh HW
  have hr : n ≤ σ.rev := by rw [Hσ.2.1.rev_eq]; have := Hσ.1.length_le; omega
  iunfold Wc at HW
  icases HW with ⟨Hk, #Hh2⟩
  iunfold keyOkV at Hk
  icases Hk with (⟨%Hn, Hf⟩ | ⟨#Hs, %c, %Hc, #Hrc⟩)
  · imodintro
    iframe Hh
    isplitl [Hf]
    · iunfold Wc
      iunfold keyOkV
      isplitl [Hf]
      · ileft; iframe Hf; ipureintro; exact Hn
      iexact Hh2
    imodintro
    iunfold checkQ
    isplitr
    · ipureintro; exact hr
    ileft; ipureintro; rw [keyValue_viewH]; exact Hn
  · imodintro
    iframe Hh
    isplitr
    · iunfold Wc
      iunfold keyOkV
      isplitr
      · iright; iframe Hs; iexists c; iframe Hrc; ipureintro; exact Hc
      iexact Hh2
    imodintro
    iunfold checkQ
    isplitr
    · ipureintro; exact hr
    iright; iexists c; iframe Hrc; ipureintro; rw [keyValue_viewH]; exact Hc

/-- **A reached revision is below a lower bound of the history** (`revOk_lb`'s, through `kvPfxP_seen`). -/
theorem revOk_lbD [go_etcd_io.raft.v3.Assumptions] (γr : ServerRaftNames) (γk : KVNames) (γ : CNamesD)
    (r : w64) :
    ⊢ cmpShare (GF := GF) γk γ -∗ kvInv γr γk -∗ k8s.revOk γk r ={⊤}=∗
      ∃ l : List (List mvcc.Change), monoListLbOwn γ.γh l ∗
        ⌜sint.Z r ≤ ((γ.σ₀.compacted + l.length : Nat) : Int)⌝ := by
  iintro #Hsh #Hkv #Hr
  iunfold cmpShare at Hsh
  icases Hsh with ⟨#Hpfx, -, #Hlb, -⟩
  iunfold k8s.revOk at Hr
  icases Hr with (%H0 | ⟨%Hpos, #Hlbz⟩)
  · imodintro
    iexists γ.σ₀.changes
    iframe Hlb
    ipureintro
    subst H0
    simp; omega
  · ihave H := kvPfxP_seen γk cmpP γ.γc okC γ.γh γ.σ₀ γr (sint.Z r) $$ Hpfx Hkv Hlbz
    iexact H

/-- **The compactors' invariant at the start** (`cinv_alloc`'s): the owner's half of the prefix's ghost variable at
the empty value (`kvPfxP_alloc`'s, the prefix holding no key-value and no change at the start). -/
theorem cinvD_alloc (γk : KVNames) (γc γh : GName) (σ₀ : KVState) (E : CoPset) :
    ghostVar (GF := GF) γc (1 : Qp).half pfxV0 ⊢ |={E}=> ∃ seen : GName, cinvD γk ⟨seen, γc, γh, σ₀⟩ := by
  iintro Hc
  imod dghostVar_alloc (GF := GF) false with ⟨%γs, Hf⟩
  imod (inv_alloc (client.kvClientN .@ cmpS) E
      iprop(∃ v, ghostVar γc (1 : Qp).half v ∗ Wc (GF := GF) γk ⟨γs, γc, γh, σ₀⟩ v)) $$ [Hc Hf] with #Hinv
  · inext; iexists pfxV0; iframe Hc
    iunfold Wc
    isplitl [Hf]
    · iunfold keyOkV; ileft; iframe Hf; ipureintro; rfl
    iunfold histOkV; iexists []
    isplitr
    · ipureintro
      exact ⟨fun s hs => by simp [pfxV0, keyValueV] at hs, fun rc hrc => by simp [pfxV0] at hrc⟩
    iapply BigSepL.bigSepL_nil.2; itrivial
  imodintro
  iexists γs
  iunfold cinvD
  iexact Hinv

/-! ### The writer's prefix (`WriterAt`'s puts of `compactor.WriteKeyShared`) -/

/-- **The writer's prefix** (`WriteKeyShared = "/k8sdist-compactor/w"` is under it). -/
def cwP : GoString := go!"/k8sdist-compactor/"

/-- The writer's owner invariant's name. -/
abbrev cwS : String := "k8sw"

/-- **The writer's discipline**: none. -/
def okW (_ : mvcc.Change) : Prop := True

/-- **The writer's ghost names**: the prefix's ghost variable (the owner's half, from `kvPfxP_alloc`), the history
and the start. -/
structure WNamesD where
  γw : GName
  γh : GName
  σ₀ : KVState

/-- **The writer's owner invariant** (nothing kept besides the view's half). -/
def winvD (γ : WNamesD) : IProp GF :=
  inv (client.kvClientN .@ cwS) iprop(∃ v : PfxV, ghostVar γ.γw (1 : Qp).half v ∗ (fun _ => iprop(True)) v)

/-- **The writer's client's KV handle**: `k8s.clientKvOk` at `dup = false` (no endpoint refuses a write, so each put
is sent at most once: the dist clients' `kvAt`, `EtcdClientDist`). Its put's update is then fired at most once and
can carry its receipt (R-a); at `dup = true` the client needs it persistent. -/
def clientKvOkNR [go_etcd_io.etcd.client.v3.Assumptions] (cl : Loc) (γk : KVNames) : IProp GF :=
  iprop(∃ api : Loc, structFieldRef go_etcd_io.etcd.client.v3.Client go!"KV" cl ↦□
      GoInterface.ok (client.kvIfaceOf api) ∗ client.isKv api γk false)

instance clientKvOkNR_persistent [go_etcd_io.etcd.client.v3.Assumptions] (cl : Loc) (γk : KVNames) :
    Persistent (clientKvOkNR (GF := GF) cl γk) := by
  unfold clientKvOkNR; infer_instance

/-- **What the writer's machine holds** (persistent). -/
def writerShare (γk : KVNames) (γ : WNamesD) : IProp GF :=
  iprop(kvPfxHP γk cwP γ.γw okW γ.γh γ.σ₀ ∗ winvD γ ∗ monoListLbOwn γ.γh γ.σ₀.changes)

instance writerShare_persistent (γk : KVNames) (γ : WNamesD) :
    Persistent (writerShare (GF := GF) γk γ) := by
  unfold writerShare winvD; infer_instance

/-- **The writer's owner invariant at the start.** -/
theorem winvD_alloc (γw γh : GName) (σ₀ : KVState) (E : CoPset) :
    ghostVar (GF := GF) γw (1 : Qp).half pfxV0 ⊢ |={E}=> winvD ⟨γw, γh, σ₀⟩ := by
  iintro Hw
  iunfold winvD
  iapply inv_alloc
  inext; iexists pfxV0; iframe Hw

/-- **The writer's put** of a key under `cwP`, at a member's KV names (fired at most once; nothing told). Its
receipt `⧗ 1` pays the share's update (R-a). -/
theorem putAuW (γk γk' : KVNames) (hs : kvSame γk' γk) (γ : WNamesD) (k v : GoString) (hk : cwP <+: k) :
    writerShare (GF := GF) γk γ ∗ ⧗ 1 ⊢ kvOpAu1 γk' (.put (client.putKeyOp k v)) (fun _ => iprop(True)) := by
  have he : etcdKV (GF := GF) γk' = etcdKV γk := funext fun σ => (etcdKV_same γk γk' hs σ).symm
  iintro ⟨#Hsh, Hr1⟩
  iunfold writerShare at Hsh
  icases Hsh with ⟨#Hpfx, #Hinv, #Hlb⟩
  iunfold winvD at Hinv
  unfold kvOpAu1 kvAu1
  rw [he]
  iapply (kvPfxP_au1H γk cwP γ.γw okW γ.γh γ.σ₀ cwS (by decide) (fun _ => iprop(True)) γ.σ₀.changes
    (kvOpStep (.put (client.putKeyOp k v))) (pfxLocal_putKey cwP k v hk) (fun _ _ _ _ _ _ _ => trivial)
    (etcd_authlease.kvOpStep_rev_le_succ _) _)
  isplitr
  · iexact Hpfx
  isplitr
  · iexact Hinv
  isplitr
  · iexact Hlb
  iframe Hr1
  iintro %σ %Hσ _ Hh -
  obtain ⟨-, -, new, hnew, -⟩ := (pfxLocal_putKey cwP k v hk).2 σ
  have hpre : σ.changes <+: (kvOpStep (.put (client.putKeyOp k v)) σ).changes := ⟨new, hnew.symm⟩
  imod (monoListAuthOwn_update (GF := GF) _ hpre) $$ Hh with ⟨Hh, -⟩
  imodintro
  iframe Hh
  isplit <;> itrivial

end aus

section client
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions]

/-- **A KV client of an auth-off view's members is a compactor machine's client at the cluster's KV names**
(`clientKvOkNR`, from `etcd_dist.isKv_of_kvClientAt`): `CompactorNode`'s arms meet `WriterAt` and `Sample` at
`Γ.kv`. -/
theorem clientKvOkNR_of_kvClientAt [π : Net.NetProtoGS] (cl api : Loc) (eps : List GoString) (V : client.WEnv GF)
    (Γ : DistView) (hauth : Γ.auth = false) :
    etcd_dist.kvClientAt cl api eps V Γ ⊢ clientKvOkNR cl Γ.kv := by
  iintro #H
  ihave #Hkv := etcd_dist.isKv_of_kvClientAt cl api eps V Γ hauth $$ H
  iunfold etcd_dist.kvClientAt at H
  icases H with ⟨-, -, #Hkf, -⟩
  iunfold clientKvOkNR
  iexists api
  iframe #

end client

end k8s_dist
end EtcdGrove
end Perennial

end
