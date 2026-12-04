/-
**`getClusterFromRemotePeers`' vocabulary** (#85 imb leg, 2026-12-04, `notes/bootstrap-imb-leg.md` P4): what a
client of a `GET /members` learns of the bytes it reads, and the one net/http fact the proof takes beyond the
assumed `http.ReadAll_resp_spec` (`http.ReadAll_respPfx_spec`, a pending hypothesis: see its docstring).
Lean-first.
-/
module

public import Proof.net.http.Boundary
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Stream
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.MembersElems
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RemotePeers
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MemberVals
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section pure

/-- A non-empty prefix of what `dropWhile` leaves of `l1` is one of what it leaves of `l1 ++ l2`. -/
theorem List.prefix_dropWhile_append {α : Type} (p : α → Bool) (l1 l2 x : List α) (hx : x ≠ [])
    (h : x <+: l1.dropWhile p) : x <+: (l1 ++ l2).dropWhile p := by
  induction l1 with
  | nil =>
    simp only [List.dropWhile_nil, List.prefix_nil] at h
    exact absurd h hx
  | cons a l ih =>
    by_cases hp : p a = true
    · rw [List.cons_append, List.dropWhile_cons_of_pos hp]
      rw [List.dropWhile_cons_of_pos hp] at h
      exact ih h
    · rw [List.cons_append, List.dropWhile_cons_of_neg hp]
      rw [List.dropWhile_cons_of_neg hp] at h
      exact h.trans (List.prefix_append _ _)

theorem List.singleton_prefix_of_head? {α : Type} {l : List α} {c : α} (h : l.head? = some c) :
    [c] <+: l := by
  cases l with
  | nil => simp at h
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact ⟨t, rfl⟩

theorem List.head?_of_singleton_prefix {α : Type} {l : List α} {c : α} (h : [c] <+: l) :
    l.head? = some c := by
  obtain ⟨t, rfl⟩ := h
  rfl

/-- **`membersBodyOk` holds of every prefix** of a body it holds of: a `null` element seen in a prefix is one of the
whole body (`membersNullElem` reads the body from its start only). What a client reading a `/members` answer up to
some point (`io.ReadAll`'s bytes, a prefix of the handler's) concludes of what it read. -/
theorem membersBodyOk_prefix {p w : List w8} (hw : membersBodyOk w) (hp : p <+: w) : membersBodyOk p := by
  rintro ⟨hhead, i, hi, hlex, hnull⟩
  obtain ⟨t, rfl⟩ := hp
  apply hw
  have hil : i < p.length := by
    rcases hi with h | h <;> exact (List.getElem?_eq_some_iff.1 h).1
  refine ⟨List.head?_of_singleton_prefix
    (List.prefix_dropWhile_append _ p t _ (by simp) (List.singleton_prefix_of_head? hhead)), i, ?_, ?_, ?_⟩
  · rw [List.getElem?_append_left hil]; exact hi
  · rw [List.take_append_of_le_length (by omega)]; exact hlex
  · rw [List.drop_append_of_le_length (by omega)]
    exact List.prefix_dropWhile_append _ _ t _ (by simp) hnull

/-- A URL `getRemotePeerURLs` returns (`remotePeerURLsOf` of an enumeration of the members) is a peer URL of a member
not named `name`. -/
theorem remotePeerURLsOf_mem {mem : GMap w64 apply.MemberM} {vs : List apply.MemberM} {name u : GoString}
    (hv : membership.memVals mem vs) (hu : u ∈ remotePeerURLsOf vs name) :
    ∃ k mm, mem !! k = some mm ∧ mm.name ≠ name ∧ u ∈ mm.peerURLs := by
  obtain ⟨keys, -, hk, hperm⟩ := hv
  unfold remotePeerURLsOf at hu
  obtain ⟨a, ha, hua⟩ := List.mem_flatMap.1 hu
  obtain ⟨ha1, ha2⟩ := List.mem_filter.1 ha
  obtain ⟨k, hkin, rfl⟩ := List.mem_map.1 (hperm.mem_iff.1 ha1)
  obtain ⟨mm, hmm⟩ := Option.isSome_iff_exists.1 ((hk k).1 hkin)
  refine ⟨k, mm, hmm, ?_, ?_⟩
  · rw [hmm] at ha2; simpa using ha2
  · rw [hmm] at hua; exact hua

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A protocol whose answers to a `GET /members` have no `null` member** (`membersBodyOk`) **and elements the
encoding/json model decodes without getting stuck** (`membersElemsOk`, h18 2026-12-04): `raftProto`'s, of any status
since #85 T4 (`raftProto_membersOk`). What `getClusterFromRemotePeers` needs of every peer address it asks. -/
def http.Proto.membersOk (P : http.Proto GF) : Prop :=
  ∀ R γk st w, R.meth = go!"GET" → R.path = membersPath →
    (P.resp R γk st w ⊢ ⌜membersBodyOk w ∧ membersElemsOk w⌝)

/-- The raft protocol's `/members` answers have no `null` member (`raftProto_resp_members`), and, given that its
answers' elements decode without getting stuck (`hE`), are `membersOk`. -/
theorem raftProto_membersOk (Rh : RaftHttp GF)
    (hE : ∀ R γk st w, R.meth = go!"GET" → R.path = membersPath →
      ((raftProto Rh).resp R γk st w ⊢ ⌜membersElemsOk w⌝)) : (raftProto Rh).membersOk := by
  intro R γk st w hm hp
  iintro #H
  ihave %h1 := raftProto_resp_members Rh R γk st w hm hp $$ H
  ihave %h2 := hE R γk st w hm hp $$ H
  ipureintro; exact ⟨h1, h2⟩

/-- Every address of the raft network (`raftHttpNet`) answers `GET /members` as `membersOk` asks, given `hE`. -/
theorem raftHttpNet_membersOk (Rh : RaftHttp GF)
    (hE : ∀ R γk st w, R.meth = go!"GET" → R.path = membersPath →
      ((raftProto Rh).resp R γk st w ⊢ ⌜membersElemsOk w⌝)) (a : GoString) :
    ((raftHttpNet Rh).proto a).membersOk :=
  raftProto_membersOk Rh hE

/-- Decoded members with no `nil` among them are owned members (`UnmarshalMembers.spec`'s post, for
`NewClusterFromMembers`). -/
theorem membersOwned_of_nonNil (ls : List Loc) (mms : List apply.MemberM) (h : null ∉ ls) :
    ([∗list] l; mm ∈ ls; mms, iprop(⌜l = null⌝ ∨ membership.memberAt (GF := GF) l 1 mm)) ⊢
      [∗list] l; mm ∈ ls; mms, membership.memberAt (GF := GF) l 1 mm :=
  BigSepL2.bigSepL2_mono fun {_ x1 _} h1 _ => by
    have hx : x1 ≠ null := fun he => h (he ▸ List.mem_of_getElem? h1)
    iintro H
    icases H with (%he | H)
    · exact absurd he hx
    · iexact H

/-- PENDING (#85 imb leg, 2026-12-04; not assumed, a hypothesis of `getClusterFromRemotePeers.wp_proof`, for the
lead). **`io.ReadAll(rd)` of a response body, with what it read a prefix of a handler's answer**: the assumed
`http.ReadAll_resp_spec` (`Proof/net/http/Axioms.lean`, `ReadAll_resp_ok`) with one more persistent fact, that the
bytes read are a prefix of some `w` of the protocol's answers (`□ ∃ w, bs <+: w ∗ resp R γk st w`), as
`respRead_spec` and `ReadFull_resp_spec` state of each read. `ReadAll_resp_spec`'s post states nothing of the bytes,
so a client that decodes them (`getClusterFromRemotePeers`) learns nothing of the protocol from them. Go:
`io.ReadAll` (go1.27.3 `io/io.go:709`) only appends what the body's `Read`s return, and each `Read` of a response
body returns the next bytes of what the server sent (`respRead_spec`). Derivable from `respRead_spec` over
Perennial's proved `io.ReadAll` (`io.ReadAll.spec`), but `respRead_spec` is not assumed either and
`io.ReadAll.spec` asks a length bound (`2^60`) that `respReader` does not carry: so either `ReadAll_resp_spec`'s
post is strengthened to this one (trusted text), or `respRead_spec` is assumed with a length bound. -/
def http.ReadAll_respPfx_spec (H : http.HttpNet GF) : Prop :=
  ∀ (rd : GoInterface) (R : http.HReq) (γk : GName) (st : w64),
    ⊢ {{ http.respReader H rd R γk st [] }}
        (App (Val (@! _root_.Perennial.io.ReadAll)) (Val #rd))
      {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
          ∃ bs : List w8, sl ↦* bs ∗ http.respReader H rd R γk st bs ∗ http.errStrOk err ∗
            □ ∃ w, ⌜bs <+: w⌝ ∗ (H.proto R.host).resp R γk st w }}

end defs

end EtcdGrove
end Perennial
