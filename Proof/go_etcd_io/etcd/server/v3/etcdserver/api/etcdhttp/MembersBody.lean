/-
**The members handler's body meets `raftProto`'s `/members` clause** (#85, 2026-12-05): `json.NewEncoder(w).Encode(ms)`
writes the slice route's encoding (`encoding.json.sliceBytes`) and a newline, each element a member's `json.Marshal`
(`membership.memberEncB`); that body is `membersBodyOk` (no depth-1 `null` element: `membersBodyOk_arrObjs`) and
`membersElemsOk` (the model's slice decoder cuts it back into the members' encodings, `arrElems_arrBytes`, each of
which decodes without getting stuck, `memNoStuck_encB_zero`); a nil slice's `null` is not an array.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.MembersEnc
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.MembersNullArr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.MembersElems
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonMemberRT

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

section body
variable [GooseExts]

/-- A member's encoding starts with `{`. -/
theorem membership.memberEncB_head (pn : Bool) (mm : apply.MemberM) :
    (membership.memberEncB pn mm).head? = some 123#8 := by
  simp only [membership.memberEncB, List.append_assoc, List.singleton_append]
  rfl

/-- A member's encoding is an object the scanner takes whole. -/
theorem membership.memberEncB_objWhole (pn : Bool) (mm : apply.MemberM) :
    objWhole (membership.memberEncB pn mm) :=
  ⟨membership.memberEncB_head pn mm, fun rest => membership.scanL_encB_app pn mm rest⟩

/-- **The members' encoding and a newline meet `raftProto`'s `/members` clause**: the slice route's bytes of a
slice whose elements encode to members' encodings, followed by `Encode`'s newline. -/
theorem membersOk_sliceBytes (s : GoSlice) (bss : List (List w8))
    (h : ∀ e ∈ bss, ∃ (pn : Bool) (mm : apply.MemberM), e = membership.memberEncB pn mm) :
    membersBodyOk (encoding.json.sliceBytes s bss ++ [10#8]) ∧
      membersElemsOk (encoding.json.sliceBytes s bss ++ [10#8]) := by
  unfold encoding.json.sliceBytes
  split
  · have hh : ((encoding.json.nullBytes ++ [10#8]).dropWhile JsonScan.spB).head? ≠ some 91#8 := by
      decide
    exact ⟨membersBodyOk_of_head _ hh, membersElemsOk_of_head _ hh⟩
  · have hobj : ∀ e ∈ bss, objWhole e := by
      intro e he
      obtain ⟨pn, mm, rfl⟩ := h e he
      exact membership.memberEncB_objWhole pn mm
    refine ⟨membersBodyOk_arrObjs bss (fun e he => ⟨(hobj e he).1, ?_⟩), ?_⟩
    · simpa using (hobj e he).2 []
    · intro es hes e he _
      rw [encoding.json.arrElems_arrBytes bss _ hobj] at hes
      cases hes
      obtain ⟨pn, mm, rfl⟩ := h e he
      exact membership.memNoStuck_encB_zero pn mm

end body

end EtcdGrove
end Perennial
