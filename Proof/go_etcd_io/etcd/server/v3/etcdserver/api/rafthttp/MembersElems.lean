/-
**A `/members` answer whose elements the encoding/json model decodes without getting stuck** (#85 imb leg, h18,
2026-12-04): `membersElemsOk w`, of the elements the model's slice route cuts out of `w` (`arrElems`), each
non-`null` one decodes into a fresh zero `membership.Member` without the generated decoder getting stuck
(`membership.memNoStuck`, the premise of `Member.JSONModelUnmarshal`'s total spec: jsongen is stuck on a repeated
`peerURLs`/`clientURLs` key, where Go's encoding/json overwrites). What `json.Unmarshal(b, &membs)` into a nil
`[]*membership.Member` needs of its bytes (`encoding.json.UnmarshalMembers.spec`). Pure (a defs module): the
definition, a body whose first value byte is not `[` (`membersElemsOk_of_head`), and prefixes
(`membersElemsOk_prefix`: the bytes a client reads of an answer).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.encoding.json.ArrElems
public import Proof.encoding.json.ScanAppend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonDecMemberT

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

section members
variable [GooseExts]

/-- **A `/members` answer whose elements decode without the model getting stuck** (pure): every non-`null` element
of the array the encoding/json model's slice route cuts out of `w` (`encoding.json.arrElems`) decodes into a fresh
zero `Member` (the slot the route allocates) without jsongen's decoder getting stuck (`membership.memNoStuck`: it is
stuck on a repeated URL key). Bodies that are not arrays (`arrElems w = none`) meet it. -/
def membersElemsOk (w : List w8) : Prop :=
  ∀ es, encoding.json.arrElems w = some es → ∀ e ∈ es, encoding.json.isNullB e = false →
    membership.memNoStuck
      (membership.memberM0 (zero_val go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member)) e

/-- The byte after the leading whitespace is the head of what `dropWhile` leaves. -/
theorem getElem?_leadSpace (w : List w8) :
    w[encoding.json.leadSpace w]? = (w.dropWhile JsonScan.spB).head? := by
  rw [encoding.json.leadSpace_takeWhile]
  have key : ∀ (v t d : List w8), v = t ++ d → v[t.length]? = d.head? := by
    intro v t d h
    subst h
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.head?_eq_getElem?]
  exact key w _ _ (List.takeWhile_append_dropWhile).symm

/-- A body whose first non-whitespace byte is not `[` is not an array: it meets `membersElemsOk`. -/
theorem membersElemsOk_of_head (w : List w8) (h : (w.dropWhile JsonScan.spB).head? ≠ some 91#8) :
    membersElemsOk w := by
  intro es hes
  unfold encoding.json.arrElems at hes
  rw [getElem?_leadSpace] at hes
  simp [h] at hes

/-- **`membersElemsOk` holds of every prefix** of a body it holds of (the bytes a client reads of an answer): the
elements the model cuts out of a prefix are those of the whole body (`encoding.json.arrElems_prefix`: each element
scan is Done before the `,`/`]` after it, inside the prefix). -/
theorem membersElemsOk_prefix {p w : List w8} (hw : membersElemsOk w) (hp : p <+: w) : membersElemsOk p :=
  fun es hes => hw es (encoding.json.arrElems_prefix hp hes)

end members

end EtcdGrove
end Perennial
