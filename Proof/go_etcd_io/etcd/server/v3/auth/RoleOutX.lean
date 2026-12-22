/-
**A role as `proto.Unmarshal` returns it** (`roleOutX`, the whole messages, owned): what it says of the state, and its
permissions frozen as protobuf messages (`EtcdPb.permRoC`), which `RoleGet` puts in its reply (#102 item 5). `ownRole`
keeps less of them (`ownPermS`: not their `state`, their size cache in an invariant of its own), so the permissions are
frozen from `ownRoleX` and not from it. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.Buckets
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbOwnFreeze

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth auth go_etcd_io.etcd.api.v3

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem auth.roleOutX_null (st : AuthState) (name : GoString) :
    roleOutX (GF := GF) null st name ⊢ ⌜st.roles !! name = none⌝ := by
  unfold roleOutX
  cases h : st.roles !! name with
  | none => iintro -; ipureintro; rfl
  | some ps =>
    iintro ⟨%rr, -, Hr⟩
    iunfold ownRoleX at Hr
    icases Hr with ⟨%s1, %n, %kp, %pl, %sc, Hp, -⟩
    ihave %Hnn := typedPointsto_not_null $$ Hp
    exact absurd rfl Hnn

theorem auth.roleOutX_some (r : Loc) (st : AuthState) (name : GoString) (hnn : r ≠ null) :
    roleOutX (GF := GF) r st name ⊢ ∃ (ps : Role) (rr : RoleRec),
      ⌜st.roles !! name = some ps ∧ rr.name = name ∧ rr.toRole = ps ∧ ps.Pairwise permLt⌝ ∗
        ownRoleX r rr := by
  unfold roleOutX
  cases h : st.roles !! name with
  | none => iintro %Hn; exact absurd Hn hnn
  | some ps =>
    iintro ⟨%rr, %Hrr, Hr⟩
    iexists ps, rr
    iframe Hr
    ipureintro; exact ⟨rfl, Hrr⟩

/-- A wire permission as a message's content, with no unknown fields. -/
def auth.permCOf (w : PermW) : EtcdPb.PermC := ⟨w.ty, w.key, w.rangeEnd, []⟩

/-- A decoded permission, frozen as a protobuf message. -/
theorem auth.ownPermX_roC (E : CoPset) (p : Loc) (w : PermW) :
    ownPermX (GF := GF) p w ⊢ |={E}=> EtcdPb.permRoC p (auth.permCOf w) := by
  unfold ownPermX
  iintro ⟨-, %st, %k, %re, %sc, Hm, #Hk, #Hre⟩
  have hf : EtcdPb.permOwnC (GF := GF) p (auth.permCOf w) ⊢ |={E}=> EtcdPb.permRoC p (auth.permCOf w) :=
    EtcdPb.permOwnC_freeze (GF := GF) p (auth.permCOf w) E
  have hi := EtcdPb.permOwnC_intro (GF := GF) p
    ({ state' := st, PermType' := w.ty, Key' := k, RangeEnd' := re, unknownFields' := slice.nil,
       sizeCache' := sc } : authpb.Permission) DFrac.discard DFrac.discard (DFrac.own 1) w.key w.rangeEnd []
    (ufWire_nil _)
  replace hi : _ ⊢ EtcdPb.permOwnC (GF := GF) p (auth.permCOf w) := hi
  iapply hf
  iapply hi
  iframe Hm Hk Hre
  iapply ownSlice_nil

/-- A decoded role's permissions, frozen. -/
theorem auth.ownPermsX_roC (E : CoPset) : ∀ (pl : List Loc) (ws : List PermW), pl.length = ws.length →
    ([∗list] x ∈ pl.zip ws, ownPermX (GF := GF) x.1 x.2) ⊢
      |={E}=> [∗list] p;k ∈ pl;ws.map auth.permCOf, EtcdPb.permRoC p k
  | [], [], _ => by
    simp only [List.map_nil]
    iintro -
    imodintro
    iapply BigSepL2.bigSepL2_nil.2
    iempintro
  | p :: pl, w :: ws, h => by
    have ih := auth.ownPermsX_roC E pl ws (by simpa using h)
    simp only [List.zip_cons_cons, List.map_cons]
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, H2⟩
    imod auth.ownPermX_roC E p w $$ H1 with H1
    imod ih $$ H2 with H2
    imodintro
    iapply BigSepL2.bigSepL2_cons.2
    iframe H1 H2
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

end lemmas

end EtcdGrove
end Perennial
