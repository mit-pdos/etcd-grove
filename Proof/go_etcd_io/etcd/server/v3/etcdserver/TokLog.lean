/-
**A simple token's binding at the requested log** (#84 part 2, C1's vocabulary; `notes/p2-AO-C1.md` §1,
reviewed: `notes/axiom-review/p2-AO-C1.md`, text OK'd by coordinator-E, #84 7439829191). Moved from the AO0
spike (`notes/p2-spike/SpikeAO.lean`) with the review's fix 3 (`tokLogD`'s index `≥ 1`).

- `tokLogD γl t u`: the requested log `γl` has a prefix with an `Authenticate` entry of `u` whose prefix and
  index (`tokIdxOf`: the entry's index − 1, the consistent index the apply reads, M1) make the token `t`.
  Over the cluster's names only: two members' bindings agree (`tokLogD_agree`).
- `tokIdxPos t`: the simple shape at an index `≥ 1`, every log-issued token's (`tokIdxPos_of_tokLogD`).
  Index `0` is `authStore.WithRoot`'s internal root token (`server/auth/store.go:1181-1210`), in no log
  entry; R1, the member fact a serving member owes (`tokIssued γa t u ∗ ⌜tokIdxPos t⌝ ⊢ tokLogD γl t u`),
  is stated with it (`notes/p2-AO.md`, "R1 restated").

Definitions and pure-over-the-log lemmas only; no member fact.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ProposeOn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- Entry `m` of the requested log is an `Authenticate` of `am` (`kvEntryOn`'s decoding). -/
def authnEntry (m : EntryModel) (am : apply.AuthenticateModel) : Prop :=
  m.typ = W32 0 ∧ m.data ≠ [] ∧ ∃ rq, apply.irrDecode m.data = some rq ∧ rq.authenticate = some am

/-- The index every member's apply gives entry `m`'s token: the consistent index the `Authenticate`
apply reads is the previous entry's (Go: `applyEntryNormal`'s deferred `SetConsistentIndex`,
`server.go:1984-1992`, and the hook `server.go:2491-2497`; measured, `examples/axiomcx/tokidx`; in the
model, M1). -/
def tokIdxOf (m : EntryModel) : w64 := W64 (uint.Z m.index - 1)

/-- Indices strictly increasing along a requested log, none `0` (what `srvIdxOkW` gives of raft's). -/
def idxStrict (L : List EntryModel) : Prop :=
  (∀ m ∈ L, 1 ≤ uint.Z m.index) ∧
    ∀ (i j : Nat) (m m' : EntryModel), L[i]? = some m → L[j]? = some m' → i < j →
      uint.Z m.index < uint.Z m'.index

/-- **A token whose index is a log entry's** (pure): the simple shape at an index `≥ 1`. Index `0` is
`authStore.WithRoot`'s internal root token (`server/auth/store.go:1181-1210`), which no log entry issues. -/
def tokIdxPos (t : GoString) : Prop :=
  ∃ (pre : GoString) (idx : w64), t = auth.simpleTok pre idx ∧ auth.tokPrefixOk pre ∧ 1 ≤ uint.Z idx

theorem idxStrict_inj (L : List EntryModel) (h : idxStrict L) (i j : Nat) (m m' : EntryModel)
    (hi : L[i]? = some m) (hj : L[j]? = some m') (he : uint.Z m.index = uint.Z m'.index) :
    i = j := by
  rcases Nat.lt_trichotomy i j with hl | rfl | hl
  · have := h.2 i j m m' hi hj hl; omega
  · rfl
  · have := h.2 j i m' m hj hi hl; omega

theorem tokIdxOf_inj (m m' : EntryModel) (h1 : 1 ≤ uint.Z m.index) (h2 : 1 ≤ uint.Z m'.index)
    (h : tokIdxOf m = tokIdxOf m') : uint.Z m.index = uint.Z m'.index := by
  unfold tokIdxOf at h
  have := congrArg (fun x : w64 => uint.Z x) h
  word

end pure

section ghost
variable [GooseExts] {GF : BundledGFunctors} [AllG GF]

/-- **The token `t` is `u`'s by the log** (persistent): a requested prefix `L` of the log `γl` has an
`Authenticate` of `u` whose prefix and entry index make `t`, at an index `≥ 1` (review fix 3: an entry at
index 1, always a bootstrap conf change, would give `WithRoot`'s index `0`). Over the cluster's names
only. -/
def tokLogD (γl : GName) (t u : GoString) : IProp GF :=
  iprop(∃ (L : List EntryModel) (i : Nat) (m : EntryModel) (am : apply.AuthenticateModel),
    monoListLbOwn γl L ∗
    ⌜idxStrict L ∧ L[i]? = some m ∧ authnEntry m am ∧ am.name = u ∧ auth.tokShape t ∧
      1 ≤ uint.Z (tokIdxOf m) ∧ t = auth.simpleTok am.simpleToken (tokIdxOf m)⌝)

instance tokLogD_persistent (γl : GName) (t u : GoString) :
    Persistent (tokLogD (GF := GF) γl t u) := by
  unfold tokLogD; infer_instance

/-- A log-issued token's index is a log entry's. -/
theorem tokIdxPos_of_tokLogD (γl : GName) (t u : GoString) :
    tokLogD (GF := GF) γl t u ⊢ ⌜tokIdxPos t⌝ := by
  unfold tokLogD
  iintro ⟨%L, %i, %m, %am, -, %H⟩
  ipureintro
  obtain ⟨-, -, -, -, ⟨pre, idx, hpre, hok⟩, h1, ht⟩ := H
  have hidx : idx = tokIdxOf m := auth.simpleTok_idx_inj _ _ _ _ (hpre.symm.trans ht)
  subst hidx
  exact ⟨pre, tokIdxOf m, hpre, hok, h1⟩

/-- **Two bindings of a token at the log name the same user** (pure over the log: the token's index is
the entry's, the entry is the one at that index of the longer of two comparable prefixes). -/
theorem tokLogD_agree (γl : GName) (t u u' : GoString) :
    tokLogD (GF := GF) γl t u ∗ tokLogD γl t u' ⊢ ⌜u = u'⌝ := by
  unfold tokLogD
  iintro ⟨⟨%L, %i, %m, %am, #HL, %H⟩, ⟨%L', %i', %m', %am', #HL', %H'⟩⟩
  ihave %Hc := mono_list_lb_valid γl L L' $$ HL HL'
  ipureintro
  obtain ⟨hs, hi, ham, hu, -, -, ht⟩ := H
  obtain ⟨hs', hi', ham', hu', -, -, ht'⟩ := H'
  have hidx : tokIdxOf m = tokIdxOf m' :=
    auth.simpleTok_idx_inj _ _ _ _ (ht.symm.trans ht')
  have hm1 : 1 ≤ uint.Z m.index := hs.1 m (List.mem_of_getElem? hi)
  have hm1' : 1 ≤ uint.Z m'.index := hs'.1 m' (List.mem_of_getElem? hi')
  have heq := tokIdxOf_inj m m' hm1 hm1' hidx
  have key : ∀ (A B : List EntryModel) (j j' : Nat) (e e' : EntryModel), idxStrict B → A <+: B →
      A[j]? = some e → B[j']? = some e' → uint.Z e.index = uint.Z e'.index → e = e' := by
    intro A B j j' e e' hB hp hj hj' he
    have hjB := prefix_getElem? hp hj
    have := idxStrict_inj B hB j j' e e' hjB hj' he
    subst this
    rw [hjB] at hj'
    exact Option.some.inj hj'
  have hmm : m = m' := by
    rcases Hc with hp | hp
    · exact key L L' i i' m m' hs' hp hi hi' heq
    · exact (key L' L i' i m' m hs hp hi' hi heq.symm).symm
  subst hmm
  obtain ⟨-, -, rq, hd, ha⟩ := ham
  obtain ⟨-, -, rq', hd', ha'⟩ := ham'
  rw [hd] at hd'
  obtain rfl := Option.some.inj hd'
  rw [ha] at ha'
  obtain rfl := Option.some.inj ha'
  rw [← hu, ← hu']

end ghost

end EtcdGrove
end Perennial
