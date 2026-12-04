/-
What the encoding/json model decodes into a `membership.Member` (json-routes, 2026-12-04: the
element dispatch's `**Member` and `*[]*Member`), as `JsonDec.lean` does for a
`ConfigChangeContext`: the same decoded subset (a compact JSON object of distinct exact field names
with values of their kinds, plain strings, one value to the scanner), without `isPromote` (a
`Member` has no such field: the real decoder skips the key; outside the subset here). Decoded from
any start `r` whose URL lists are nil (`ReadMembers` presets the `ID`), and the heap side
`membership.memOwn` (a `*Member` field by field, as `ccOwn`). `CcM`'s `promote` is unused.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonDecOwn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- **One member `k: v` of a `Member`'s JSON decoded into `r`** (`jdecMember_Member` at an exact
field name): `ccSet`'s, but `isPromote`, which is no field of a `Member`. -/
def membership.memSet (k : List w8) (v : membership.JVal) (r : membership.CcM) :
    Option membership.CcM :=
  if k = go!"isPromote" then none else membership.ccSet k v r

/-- The members decoded in order into `r`. -/
def membership.memFold : List (List w8 × membership.JVal) → membership.CcM → Option membership.CcM
  | [], r => some r
  | (k, v) :: ms, r => (membership.memSet k v r).bind (membership.memFold ms)

open Classical in
/-- **What the encoding/json model decodes `bs` into, in a `Member` holding `m0`**: `some` exactly
when `bs` is one value to the scanner and the JSON of an object of distinct keys whose members
`memFold` decodes from `m0`; then that decoding. -/
def membership.memDecode (m0 : apply.MemberM) (bs : List w8) : Option apply.MemberM :=
  if h : JsonScan.scanL bs true = (0, bs.length) ∧
      ∃ ms, (ms.map Prod.fst).Nodup ∧ (membership.memFold ms ⟨m0, false⟩).isSome ∧
        membership.jobj ms = bs then
    (membership.memFold (Classical.choose h.2) ⟨m0, false⟩).map (·.m)
  else none

theorem membership.memDecode_some {m0 m : apply.MemberM} {bs : List w8}
    (h : membership.memDecode m0 bs = some m) :
    JsonScan.scanL bs true = (0, bs.length) ∧
      ∃ ms r, (ms.map Prod.fst).Nodup ∧ membership.jobj ms = bs ∧
        membership.memFold ms ⟨m0, false⟩ = some r ∧ r.m = m := by
  unfold membership.memDecode at h
  split at h
  · rename_i hh
    obtain ⟨hnd, -, hobj⟩ := Classical.choose_spec hh.2
    cases hf : membership.memFold (Classical.choose hh.2) ⟨m0, false⟩ with
    | none => rw [hf] at h; cases h
    | some r =>
      rw [hf] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨hh.1, _, r, hnd, hobj, hf, h⟩
  · cases h

/-- A member `memSet` decodes has a plain key. -/
theorem membership.memSet_key_plain {k : List w8} {v : membership.JVal} {r r' : membership.CcM}
    (h : membership.memSet k v r = some r') : membership.plainStr k := by
  unfold membership.memSet at h
  split at h
  · cases h
  · exact membership.ccSet_key_plain h

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]

include sem package_sem in
open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- **A `*Member` `p` holding `r.m`**, field by field (as `ccOwn`): its URL lists owned, and nil
while their key has not been decoded (`seen`). -/
def membership.memOwn (p : Loc) (r : membership.CcM) (seen : List GoString) : IProp GF :=
  iprop(∃ (sp sc : GoSlice),
    structFieldRef membership.Member go!"ID" p ↦ (r.m.id : go_etcd_io.etcd.client.pkg.v3.types.ID) ∗
    structFieldRef membership.RaftAttributes go!"PeerURLs"
      (structFieldRef membership.Member go!"RaftAttributes" p) ↦ sp ∗
    structFieldRef membership.RaftAttributes go!"IsLearner"
      (structFieldRef membership.Member go!"RaftAttributes" p) ↦ r.m.isLearner ∗
    structFieldRef membership.Attributes go!"Name"
      (structFieldRef membership.Member go!"Attributes" p) ↦ r.m.name ∗
    structFieldRef membership.Attributes go!"ClientURLs"
      (structFieldRef membership.Member go!"Attributes" p) ↦ sc ∗
    sp ↦* r.m.peerURLs ∗ sc ↦* r.m.clientURLs ∗
    ⌜(go!"peerURLs" ∉ seen → sp = slice.nil) ∧ (go!"clientURLs" ∉ seen → sc = slice.nil)⌝)

open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- The start of a decoding into the `Member` `v` (its URL lists nil). -/
def membership.memberM0 (v : membership.Member) : apply.MemberM :=
  ⟨v.ID', [], v.RaftAttributes'.IsLearner', v.Attributes'.Name', [], true⟩

include sem package_sem in
open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- What decoding into `*p` leaves when the bytes decode to `m`: the struct with `m`'s fields and
URL lists (fresh slices). -/
def membership.memDecPost (p : Loc) (m : apply.MemberM) : IProp GF :=
  iprop(∃ v' : membership.Member, p ↦ v' ∗ v'.RaftAttributes'.PeerURLs' ↦* m.peerURLs ∗
    v'.Attributes'.ClientURLs' ↦* m.clientURLs ∗
    ⌜v'.ID' = m.id ∧ v'.RaftAttributes'.IsLearner' = m.isLearner ∧ v'.Attributes'.Name' = m.name⌝)

end defs

end EtcdGrove
end Perennial
