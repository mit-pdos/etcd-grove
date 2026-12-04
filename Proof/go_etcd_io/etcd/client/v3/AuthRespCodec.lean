/-
**The Auth service's replies as protobuf's codec** (#81 K-a2, step S6 preparation, 2026-12-04; design
`grpc/ka1/DESIGN.md` §2.2; survey rows 29-33, blocker D): the five admin replies of `InvAuthConn.lean`
(`pbAuthUserAddResponse`, `pbAuthUserGrantRoleResponse`, `pbAuthRoleAddResponse`,
`pbAuthRoleGrantPermissionResponse`, `pbAuthEnableResponse`) restated over their instances
(`PbAuth*Response.lean`), with the bridge `CodecAtE` to each, read through `fun _ => ()` (the model is `Unit`).

As `StringValueCodec.lean` (the template), but a **frozen reply**:
- `send` := the instance's frozen message at some content, `∃ c, (pbXRespC).data.roC l c` (no `⌜toM c = m⌝`:
  the model is `Unit`). The old `send`, `⌜l ≠ null⌝`, holds nothing, so it does not give the new one; the
  producer's route is `xRepSendU_of_lit`: the handler's struct literal (its `Header` frozen or nil) is an
  owned message by the instance's intro law, frozen by the instance's freeze law (#37's, a hypothesis here).
- `recv` stays the old `True` (the client reads none of these replies, `InvAuthConn.lean`'s header), so
  the bridge needs no freeze law and the consumers keep their proofs unchanged.
`blank`, `own` and `wireLen` stay the old model's (`wireLen` is the default `grpcMsgMax`: the send clause's
size bound is vacuous). The wire's encodings `xRepEnc` are heap-free (`wireEncRel` over the instance's
content record, encoder and `UfValid`).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import Proof.go_etcd_io.etcd.client.v3.InvAuthConn
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserAddResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGrantRoleResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleAddResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGrantPermissionResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthEnableResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

/-! ### `AuthUserAddResponse` -/

/-! ### `AuthUserAddResponse` -/

/-- **The encodings of a `*pb.AuthUserAddResponse`** (heap-free): `authUserAddRespEnc` of any content with valid
unknown fields (the model is `Unit`: the client reads nothing of the reply). -/
def authUserAddRepEnc : Unit → List w8 → Prop :=
  wireEncRel (fun _ : AuthUserAddRespC => ()) authUserAddRespUfValid authUserAddRespEnc

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **A sender's `*pb.AuthUserAddResponse`** (S6's restated `send`, a frozen reply): the instance's frozen
message at some content. -/
def authUserAddRepSendU (l : Loc) (_ : Unit) : IProp GF :=
  iprop(∃ c : AuthUserAddRespC, (pbAuthUserAddRespC (GF := GF)).data.roC l c)

/-- **`pbAuthUserAddResponse` restated over the instance** (`authUserAddRepSendU`; its `recv` stays `True`: the
client reads nothing of the reply, so the receive clause needs no freeze law). -/
def pbAuthUserAddResponseU : ProtoMsg GF :=
  { pbAuthUserAddResponse with send := authUserAddRepSendU }

theorem pbAuthUserAddResponseU_send : (pbAuthUserAddResponseU (GF := GF)).send = authUserAddRepSendU := rfl

/-- **The instance's freeze law** (#37's, to come): an owned `AuthUserAddResponse` can be frozen. -/
abbrev authUserAddRespFreezeLaw : Prop :=
  ∀ (l : Loc) (c : AuthUserAddRespC),
    (pbAuthUserAddRespO (GF := GF)).ownC l c ⊢ |={⊤}=> (pbAuthUserAddRespC (GF := GF)).data.roC l c

open Iris.ProofMode in
/-- **The producer's route to the restated `send`** (the old `send`, `⌜l ≠ null⌝`, does not give it: it
holds nothing): a struct literal with a frozen (or nil) `Header` is an owned message (the instance's
intro law), frozen by the instance's freeze law. -/
theorem authUserAddRepSendU_of_lit (hfz : authUserAddRespFreezeLaw (GF := GF)) (l : Loc)
    (v : etcdserverpb.AuthUserAddResponse) (oh : Option HdrC) (du : DFrac) (uf : List w8)
    (hu : ufWire authUserAddRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      |={⊤}=> authUserAddRepSendU (GF := GF) l () := by
  have hfz' : authUserAddRespOwnC l ⟨oh, uf⟩ ⊢ |={⊤}=> authUserAddRespRoC (GF := GF) l ⟨oh, uf⟩ := hfz l _
  iintro H
  ihave Ho := authUserAddRespOwnC_intro l v oh du uf hu $$ H
  ihave Hr := hfz' $$ Ho
  imod Hr with Hr
  imodintro
  unfold authUserAddRepSendU
  rw [pbAuthUserAddRespC_roC]
  iexists (⟨oh, uf⟩ : AuthUserAddRespC)
  iexact Hr

open Iris.ProofMode in
/-- **The restated `pbAuthUserAddResponse` is protobuf's codec at `pbAuthUserAddRespC`** (no hypothesis). -/
theorem pbAuthUserAddResponseU_codecAt :
    (pbAuthUserAddResponseU (GF := GF)).CodecAtE authUserAddRepEnc pbAuthUserAddRespC pbAuthUserAddRespO (fun _ => ()) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, hu, rfl⟩
    exact ⟨c, rfl, trivial, (pbAuthUserAddRespC_ufValid c).2 hu, rfl⟩
  · -- the sender's message: frozen, comes back
    intro l ⟨⟩
    rw [pbAuthUserAddResponseU_send]
    unfold authUserAddRepSendU
    rw [pbAuthUserAddRespC_roC]
    iintro ⟨%c, #Hc⟩
    ihave %Hu := authUserAddRespRoC_valid l c $$ Hc
    iexists PbHold.frozen, c
    simp only [pbHeld, pbAuthUserAddRespC_roC]
    isplitr
    · ipureintro
      exact ⟨rfl, fun _ => ⟨c, rfl, Hu, rfl⟩,
        fun h => absurd h (Nat.lt_irrefl _)⟩
    isplitr
    · iexact Hc
    · iintro -
      iexists c
      iexact Hc
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val etcdserverpb.AuthUserAddResponse)) ⊢ authUserAddRespAny l
    unfold authUserAddRespAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: nothing to give
    intro l c _ _ _
    show _ ⊢ |={⊤}=> iprop(True ∗ True)
    iintro -
    imodintro
    isplitl [] <;> ipureintro <;> trivial

end defs

/-! ### `AuthUserGrantRoleResponse` -/

/-- **The encodings of a `*pb.AuthUserGrantRoleResponse`** (heap-free): `authUserGrantRoleRespEnc` of any content with valid
unknown fields (the model is `Unit`: the client reads nothing of the reply). -/
def authUserGrantRoleRepEnc : Unit → List w8 → Prop :=
  wireEncRel (fun _ : AuthUserGrantRoleRespC => ()) authUserGrantRoleRespUfValid authUserGrantRoleRespEnc

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **A sender's `*pb.AuthUserGrantRoleResponse`** (S6's restated `send`, a frozen reply): the instance's frozen
message at some content. -/
def authUserGrantRoleRepSendU (l : Loc) (_ : Unit) : IProp GF :=
  iprop(∃ c : AuthUserGrantRoleRespC, (pbAuthUserGrantRoleRespC (GF := GF)).data.roC l c)

/-- **`pbAuthUserGrantRoleResponse` restated over the instance** (`authUserGrantRoleRepSendU`; its `recv` stays `True`: the
client reads nothing of the reply, so the receive clause needs no freeze law). -/
def pbAuthUserGrantRoleResponseU : ProtoMsg GF :=
  { pbAuthUserGrantRoleResponse with send := authUserGrantRoleRepSendU }

theorem pbAuthUserGrantRoleResponseU_send : (pbAuthUserGrantRoleResponseU (GF := GF)).send = authUserGrantRoleRepSendU := rfl

/-- **The instance's freeze law** (#37's, to come): an owned `AuthUserGrantRoleResponse` can be frozen. -/
abbrev authUserGrantRoleRespFreezeLaw : Prop :=
  ∀ (l : Loc) (c : AuthUserGrantRoleRespC),
    (pbAuthUserGrantRoleRespO (GF := GF)).ownC l c ⊢ |={⊤}=> (pbAuthUserGrantRoleRespC (GF := GF)).data.roC l c

open Iris.ProofMode in
/-- **The producer's route to the restated `send`** (the old `send`, `⌜l ≠ null⌝`, does not give it: it
holds nothing): a struct literal with a frozen (or nil) `Header` is an owned message (the instance's
intro law), frozen by the instance's freeze law. -/
theorem authUserGrantRoleRepSendU_of_lit (hfz : authUserGrantRoleRespFreezeLaw (GF := GF)) (l : Loc)
    (v : etcdserverpb.AuthUserGrantRoleResponse) (oh : Option HdrC) (du : DFrac) (uf : List w8)
    (hu : ufWire authUserGrantRoleRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      |={⊤}=> authUserGrantRoleRepSendU (GF := GF) l () := by
  have hfz' : authUserGrantRoleRespOwnC l ⟨oh, uf⟩ ⊢ |={⊤}=> authUserGrantRoleRespRoC (GF := GF) l ⟨oh, uf⟩ := hfz l _
  iintro H
  ihave Ho := authUserGrantRoleRespOwnC_intro l v oh du uf hu $$ H
  ihave Hr := hfz' $$ Ho
  imod Hr with Hr
  imodintro
  unfold authUserGrantRoleRepSendU
  rw [pbAuthUserGrantRoleRespC_roC]
  iexists (⟨oh, uf⟩ : AuthUserGrantRoleRespC)
  iexact Hr

open Iris.ProofMode in
/-- **The restated `pbAuthUserGrantRoleResponse` is protobuf's codec at `pbAuthUserGrantRoleRespC`** (no hypothesis). -/
theorem pbAuthUserGrantRoleResponseU_codecAt :
    (pbAuthUserGrantRoleResponseU (GF := GF)).CodecAtE authUserGrantRoleRepEnc pbAuthUserGrantRoleRespC pbAuthUserGrantRoleRespO (fun _ => ()) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, hu, rfl⟩
    exact ⟨c, rfl, trivial, (pbAuthUserGrantRoleRespC_ufValid c).2 hu, rfl⟩
  · -- the sender's message: frozen, comes back
    intro l ⟨⟩
    rw [pbAuthUserGrantRoleResponseU_send]
    unfold authUserGrantRoleRepSendU
    rw [pbAuthUserGrantRoleRespC_roC]
    iintro ⟨%c, #Hc⟩
    ihave %Hu := authUserGrantRoleRespRoC_valid l c $$ Hc
    iexists PbHold.frozen, c
    simp only [pbHeld, pbAuthUserGrantRoleRespC_roC]
    isplitr
    · ipureintro
      exact ⟨rfl, fun _ => ⟨c, rfl, Hu, rfl⟩,
        fun h => absurd h (Nat.lt_irrefl _)⟩
    isplitr
    · iexact Hc
    · iintro -
      iexists c
      iexact Hc
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val etcdserverpb.AuthUserGrantRoleResponse)) ⊢ authUserGrantRoleRespAny l
    unfold authUserGrantRoleRespAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: nothing to give
    intro l c _ _ _
    show _ ⊢ |={⊤}=> iprop(True ∗ True)
    iintro -
    imodintro
    isplitl [] <;> ipureintro <;> trivial

end defs

/-! ### `AuthRoleAddResponse` -/

/-- **The encodings of a `*pb.AuthRoleAddResponse`** (heap-free): `authRoleAddRespEnc` of any content with valid
unknown fields (the model is `Unit`: the client reads nothing of the reply). -/
def authRoleAddRepEnc : Unit → List w8 → Prop :=
  wireEncRel (fun _ : AuthRoleAddRespC => ()) authRoleAddRespUfValid authRoleAddRespEnc

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **A sender's `*pb.AuthRoleAddResponse`** (S6's restated `send`, a frozen reply): the instance's frozen
message at some content. -/
def authRoleAddRepSendU (l : Loc) (_ : Unit) : IProp GF :=
  iprop(∃ c : AuthRoleAddRespC, (pbAuthRoleAddRespC (GF := GF)).data.roC l c)

/-- **`pbAuthRoleAddResponse` restated over the instance** (`authRoleAddRepSendU`; its `recv` stays `True`: the
client reads nothing of the reply, so the receive clause needs no freeze law). -/
def pbAuthRoleAddResponseU : ProtoMsg GF :=
  { pbAuthRoleAddResponse with send := authRoleAddRepSendU }

theorem pbAuthRoleAddResponseU_send : (pbAuthRoleAddResponseU (GF := GF)).send = authRoleAddRepSendU := rfl

/-- **The instance's freeze law** (#37's, to come): an owned `AuthRoleAddResponse` can be frozen. -/
abbrev authRoleAddRespFreezeLaw : Prop :=
  ∀ (l : Loc) (c : AuthRoleAddRespC),
    (pbAuthRoleAddRespO (GF := GF)).ownC l c ⊢ |={⊤}=> (pbAuthRoleAddRespC (GF := GF)).data.roC l c

open Iris.ProofMode in
/-- **The producer's route to the restated `send`** (the old `send`, `⌜l ≠ null⌝`, does not give it: it
holds nothing): a struct literal with a frozen (or nil) `Header` is an owned message (the instance's
intro law), frozen by the instance's freeze law. -/
theorem authRoleAddRepSendU_of_lit (hfz : authRoleAddRespFreezeLaw (GF := GF)) (l : Loc)
    (v : etcdserverpb.AuthRoleAddResponse) (oh : Option HdrC) (du : DFrac) (uf : List w8)
    (hu : ufWire authRoleAddRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      |={⊤}=> authRoleAddRepSendU (GF := GF) l () := by
  have hfz' : authRoleAddRespOwnC l ⟨oh, uf⟩ ⊢ |={⊤}=> authRoleAddRespRoC (GF := GF) l ⟨oh, uf⟩ := hfz l _
  iintro H
  ihave Ho := authRoleAddRespOwnC_intro l v oh du uf hu $$ H
  ihave Hr := hfz' $$ Ho
  imod Hr with Hr
  imodintro
  unfold authRoleAddRepSendU
  rw [pbAuthRoleAddRespC_roC]
  iexists (⟨oh, uf⟩ : AuthRoleAddRespC)
  iexact Hr

open Iris.ProofMode in
/-- **The restated `pbAuthRoleAddResponse` is protobuf's codec at `pbAuthRoleAddRespC`** (no hypothesis). -/
theorem pbAuthRoleAddResponseU_codecAt :
    (pbAuthRoleAddResponseU (GF := GF)).CodecAtE authRoleAddRepEnc pbAuthRoleAddRespC pbAuthRoleAddRespO (fun _ => ()) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, hu, rfl⟩
    exact ⟨c, rfl, trivial, (pbAuthRoleAddRespC_ufValid c).2 hu, rfl⟩
  · -- the sender's message: frozen, comes back
    intro l ⟨⟩
    rw [pbAuthRoleAddResponseU_send]
    unfold authRoleAddRepSendU
    rw [pbAuthRoleAddRespC_roC]
    iintro ⟨%c, #Hc⟩
    ihave %Hu := authRoleAddRespRoC_valid l c $$ Hc
    iexists PbHold.frozen, c
    simp only [pbHeld, pbAuthRoleAddRespC_roC]
    isplitr
    · ipureintro
      exact ⟨rfl, fun _ => ⟨c, rfl, Hu, rfl⟩,
        fun h => absurd h (Nat.lt_irrefl _)⟩
    isplitr
    · iexact Hc
    · iintro -
      iexists c
      iexact Hc
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val etcdserverpb.AuthRoleAddResponse)) ⊢ authRoleAddRespAny l
    unfold authRoleAddRespAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: nothing to give
    intro l c _ _ _
    show _ ⊢ |={⊤}=> iprop(True ∗ True)
    iintro -
    imodintro
    isplitl [] <;> ipureintro <;> trivial

end defs

/-! ### `AuthRoleGrantPermissionResponse` -/

/-- **The encodings of a `*pb.AuthRoleGrantPermissionResponse`** (heap-free): `authRoleGrantPermissionRespEnc` of any content with valid
unknown fields (the model is `Unit`: the client reads nothing of the reply). -/
def authRoleGrantPermissionRepEnc : Unit → List w8 → Prop :=
  wireEncRel (fun _ : AuthRoleGrantPermissionRespC => ()) authRoleGrantPermissionRespUfValid authRoleGrantPermissionRespEnc

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **A sender's `*pb.AuthRoleGrantPermissionResponse`** (S6's restated `send`, a frozen reply): the instance's frozen
message at some content. -/
def authRoleGrantPermissionRepSendU (l : Loc) (_ : Unit) : IProp GF :=
  iprop(∃ c : AuthRoleGrantPermissionRespC, (pbAuthRoleGrantPermissionRespC (GF := GF)).data.roC l c)

/-- **`pbAuthRoleGrantPermissionResponse` restated over the instance** (`authRoleGrantPermissionRepSendU`; its `recv` stays `True`: the
client reads nothing of the reply, so the receive clause needs no freeze law). -/
def pbAuthRoleGrantPermissionResponseU : ProtoMsg GF :=
  { pbAuthRoleGrantPermissionResponse with send := authRoleGrantPermissionRepSendU }

theorem pbAuthRoleGrantPermissionResponseU_send : (pbAuthRoleGrantPermissionResponseU (GF := GF)).send = authRoleGrantPermissionRepSendU := rfl

/-- **The instance's freeze law** (#37's, to come): an owned `AuthRoleGrantPermissionResponse` can be frozen. -/
abbrev authRoleGrantPermissionRespFreezeLaw : Prop :=
  ∀ (l : Loc) (c : AuthRoleGrantPermissionRespC),
    (pbAuthRoleGrantPermissionRespO (GF := GF)).ownC l c ⊢ |={⊤}=> (pbAuthRoleGrantPermissionRespC (GF := GF)).data.roC l c

open Iris.ProofMode in
/-- **The producer's route to the restated `send`** (the old `send`, `⌜l ≠ null⌝`, does not give it: it
holds nothing): a struct literal with a frozen (or nil) `Header` is an owned message (the instance's
intro law), frozen by the instance's freeze law. -/
theorem authRoleGrantPermissionRepSendU_of_lit (hfz : authRoleGrantPermissionRespFreezeLaw (GF := GF)) (l : Loc)
    (v : etcdserverpb.AuthRoleGrantPermissionResponse) (oh : Option HdrC) (du : DFrac) (uf : List w8)
    (hu : ufWire authRoleGrantPermissionRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      |={⊤}=> authRoleGrantPermissionRepSendU (GF := GF) l () := by
  have hfz' : authRoleGrantPermissionRespOwnC l ⟨oh, uf⟩ ⊢ |={⊤}=> authRoleGrantPermissionRespRoC (GF := GF) l ⟨oh, uf⟩ := hfz l _
  iintro H
  ihave Ho := authRoleGrantPermissionRespOwnC_intro l v oh du uf hu $$ H
  ihave Hr := hfz' $$ Ho
  imod Hr with Hr
  imodintro
  unfold authRoleGrantPermissionRepSendU
  rw [pbAuthRoleGrantPermissionRespC_roC]
  iexists (⟨oh, uf⟩ : AuthRoleGrantPermissionRespC)
  iexact Hr

open Iris.ProofMode in
/-- **The restated `pbAuthRoleGrantPermissionResponse` is protobuf's codec at `pbAuthRoleGrantPermissionRespC`** (no hypothesis). -/
theorem pbAuthRoleGrantPermissionResponseU_codecAt :
    (pbAuthRoleGrantPermissionResponseU (GF := GF)).CodecAtE authRoleGrantPermissionRepEnc pbAuthRoleGrantPermissionRespC pbAuthRoleGrantPermissionRespO (fun _ => ()) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, hu, rfl⟩
    exact ⟨c, rfl, trivial, (pbAuthRoleGrantPermissionRespC_ufValid c).2 hu, rfl⟩
  · -- the sender's message: frozen, comes back
    intro l ⟨⟩
    rw [pbAuthRoleGrantPermissionResponseU_send]
    unfold authRoleGrantPermissionRepSendU
    rw [pbAuthRoleGrantPermissionRespC_roC]
    iintro ⟨%c, #Hc⟩
    ihave %Hu := authRoleGrantPermissionRespRoC_valid l c $$ Hc
    iexists PbHold.frozen, c
    simp only [pbHeld, pbAuthRoleGrantPermissionRespC_roC]
    isplitr
    · ipureintro
      exact ⟨rfl, fun _ => ⟨c, rfl, Hu, rfl⟩,
        fun h => absurd h (Nat.lt_irrefl _)⟩
    isplitr
    · iexact Hc
    · iintro -
      iexists c
      iexact Hc
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val etcdserverpb.AuthRoleGrantPermissionResponse)) ⊢ authRoleGrantPermissionRespAny l
    unfold authRoleGrantPermissionRespAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: nothing to give
    intro l c _ _ _
    show _ ⊢ |={⊤}=> iprop(True ∗ True)
    iintro -
    imodintro
    isplitl [] <;> ipureintro <;> trivial

end defs

/-! ### `AuthEnableResponse` -/

/-- **The encodings of a `*pb.AuthEnableResponse`** (heap-free): `authEnableRespEnc` of any content with valid
unknown fields (the model is `Unit`: the client reads nothing of the reply). -/
def authEnableRepEnc : Unit → List w8 → Prop :=
  wireEncRel (fun _ : AuthEnableRespC => ()) authEnableRespUfValid authEnableRespEnc

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **A sender's `*pb.AuthEnableResponse`** (S6's restated `send`, a frozen reply): the instance's frozen
message at some content. -/
def authEnableRepSendU (l : Loc) (_ : Unit) : IProp GF :=
  iprop(∃ c : AuthEnableRespC, (pbAuthEnableRespC (GF := GF)).data.roC l c)

/-- **`pbAuthEnableResponse` restated over the instance** (`authEnableRepSendU`; its `recv` stays `True`: the
client reads nothing of the reply, so the receive clause needs no freeze law). -/
def pbAuthEnableResponseU : ProtoMsg GF :=
  { pbAuthEnableResponse with send := authEnableRepSendU }

theorem pbAuthEnableResponseU_send : (pbAuthEnableResponseU (GF := GF)).send = authEnableRepSendU := rfl

/-- **The instance's freeze law** (#37's, to come): an owned `AuthEnableResponse` can be frozen. -/
abbrev authEnableRespFreezeLaw : Prop :=
  ∀ (l : Loc) (c : AuthEnableRespC),
    (pbAuthEnableRespO (GF := GF)).ownC l c ⊢ |={⊤}=> (pbAuthEnableRespC (GF := GF)).data.roC l c

open Iris.ProofMode in
/-- **The producer's route to the restated `send`** (the old `send`, `⌜l ≠ null⌝`, does not give it: it
holds nothing): a struct literal with a frozen (or nil) `Header` is an owned message (the instance's
intro law), frozen by the instance's freeze law. -/
theorem authEnableRepSendU_of_lit (hfz : authEnableRespFreezeLaw (GF := GF)) (l : Loc)
    (v : etcdserverpb.AuthEnableResponse) (oh : Option HdrC) (du : DFrac) (uf : List w8)
    (hu : ufWire authEnableRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      |={⊤}=> authEnableRepSendU (GF := GF) l () := by
  have hfz' : authEnableRespOwnC l ⟨oh, uf⟩ ⊢ |={⊤}=> authEnableRespRoC (GF := GF) l ⟨oh, uf⟩ := hfz l _
  iintro H
  ihave Ho := authEnableRespOwnC_intro l v oh du uf hu $$ H
  ihave Hr := hfz' $$ Ho
  imod Hr with Hr
  imodintro
  unfold authEnableRepSendU
  rw [pbAuthEnableRespC_roC]
  iexists (⟨oh, uf⟩ : AuthEnableRespC)
  iexact Hr

open Iris.ProofMode in
/-- **The restated `pbAuthEnableResponse` is protobuf's codec at `pbAuthEnableRespC`** (no hypothesis). -/
theorem pbAuthEnableResponseU_codecAt :
    (pbAuthEnableResponseU (GF := GF)).CodecAtE authEnableRepEnc pbAuthEnableRespC pbAuthEnableRespO (fun _ => ()) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, hu, rfl⟩
    exact ⟨c, rfl, trivial, (pbAuthEnableRespC_ufValid c).2 hu, rfl⟩
  · -- the sender's message: frozen, comes back
    intro l ⟨⟩
    rw [pbAuthEnableResponseU_send]
    unfold authEnableRepSendU
    rw [pbAuthEnableRespC_roC]
    iintro ⟨%c, #Hc⟩
    ihave %Hu := authEnableRespRoC_valid l c $$ Hc
    iexists PbHold.frozen, c
    simp only [pbHeld, pbAuthEnableRespC_roC]
    isplitr
    · ipureintro
      exact ⟨rfl, fun _ => ⟨c, rfl, Hu, rfl⟩,
        fun h => absurd h (Nat.lt_irrefl _)⟩
    isplitr
    · iexact Hc
    · iintro -
      iexists c
      iexact Hc
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val etcdserverpb.AuthEnableResponse)) ⊢ authEnableRespAny l
    unfold authEnableRespAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: nothing to give
    intro l c _ _ _
    show _ ⊢ |={⊤}=> iprop(True ∗ True)
    iintro -
    imodintro
    isplitl [] <;> ipureintro <;> trivial

end defs

end EtcdGrove
end Perennial
