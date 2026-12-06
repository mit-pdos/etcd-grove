/-
DRAFT (i88-savedb, 2026-12-06; design only, not imported by anything): the statements of the fix of
`snap.Snapshotter.SaveDBFrom.wp_proof`'s saved-file receipt (`/shared/tmp/zeldovich-coordinator/issue88/savedb/FIX.md`),
typechecked. Nothing here is used; the real change edits `Spec/go_etcd_io/bbolt/Api.lean`,
`Spec/.../snap/Snapshotter__SaveDBFrom.lean`, `Stream.lean`'s `snapSReq`, `Net.lean`'s `netSnapBundle`, ...
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter__SaveDBFrom
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Stream
import all Spec.go_etcd_io.bbolt.Api
import Proof.go_etcd_io.bbolt.Inv.FileImg

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

/-! ### bbolt's API (`Spec/go_etcd_io/bbolt/Api.lean`): the pure txid bound, and its law -/

namespace bbolt

open Fs

/-- DRAFT **The txid of the committed state the bytes `bs` are an image of is at most `T`** (pure;
sealed in the real API, `@[no_expose]`): `fileRcpt`'s bound without its receipt. -/
@[no_expose] def boltImageLeD [GooseExts] (bs : List w8) (T : Nat) : Prop :=
  ∀ C, fileImage bs C → C.metaOk → C.txid ≤ T

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- DRAFT law: a receipt of a bound of the bytes' txid is their `boltImageRcpt`. -/
theorem boltImageRcpt_of_leD (bs : List w8) (T : Nat) (h : boltImageLeD bs T) :
    ⧖ T ⊢ boltImageRcpt (GF := GF) bs := by
  unfold boltImageRcpt fileRcpt
  iintro #H
  iright
  iexists T
  iframe H
  ipureintro
  exact h

end
end bbolt

namespace backend
/-- DRAFT the backend's name of it (as `backend.boltImage`). -/
def boltImageLeD [GooseExts] (bs : List w8) (T : Nat) : Prop := bbolt.boltImageLeD bs T
end backend

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open snap in
/-- DRAFT (recommended form, "T-form") `SaveDBFrom`'s spec with the receipt as an input: the stream's
complete images have their txid at most `T` (pure, beside `boltImage`), and `⧖ T`. -/
abbrev snap.Snapshotter.SaveDBFrom.specT : Prop :=
  ∀ (ss : Loc) (sd : GoString) (rd : GoInterface) (Src : List w8 → IProp GF) (Pre Φ : List w8 → Prop)
    (e : GoInterface) (r0 : List w8) (id : w64) (D : backend.Data) (γd : GName)
    (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF) (T : Nat),
  (∀ t, Φ (r0 ++ t) → backend.boltImage t D ∧ backend.boltImageLeD t T) →
  {{ isSnapshotter (GF := GF) ss sd ∗ snapDirInvH sd γd img Rm ∗
      http.streamReaderOk rd Src Pre Φ e ∗ http.ioEOF e ∗ Src r0 ∗ □ img id D ∗ ⧖ T }}
    (App (App (Val (ss @!! go.GoType.PointerType
        _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter.ty @!!
        go!"SaveDBFrom")) (Val #rd)) (Val #id))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err); http.errStrOk err ∗
      ∃ t : List w8, Src (r0 ++ t) ∗
        (⌜err = GoInterface.nil⌝ -∗ ⌜Φ (r0 ++ t) ∧ 0 ≤ sint.Z n⌝ ∗ snapSaved γd id) }}

open snap in
/-- DRAFT (alternative, coordinator-E's "wand form") the receipt of each complete image as a persistent wand,
over the file extension's instances (`backend.onFs`, as the directory's files are). -/
abbrev snap.Snapshotter.SaveDBFrom.specW : Prop :=
  ∀ (ss : Loc) (sd : GoString) (rd : GoInterface) (Src : List w8 → IProp GF) (Pre Φ : List w8 → Prop)
    (e : GoInterface) (r0 : List w8) (id : w64) (D : backend.Data) (γd : GName)
    (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF),
  (∀ t, Φ (r0 ++ t) → backend.boltImage t D) →
  {{ isSnapshotter (GF := GF) ss sd ∗ snapDirInvH sd γd img Rm ∗
      http.streamReaderOk rd Src Pre Φ e ∗ http.ioEOF e ∗ Src r0 ∗ □ img id D ∗
      □ (∀ t, ⌜Φ (r0 ++ t)⌝ -∗ backend.onFs (bbolt.boltImageRcpt t)) }}
    (App (App (Val (ss @!! go.GoType.PointerType
        _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter.ty @!!
        go!"SaveDBFrom")) (Val #rd)) (Val #id))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err); http.errStrOk err ∗
      ∃ t : List w8, Src (r0 ++ t) ∗
        (⌜err = GoInterface.nil⌝ -∗ ⌜Φ (r0 ++ t) ∧ 0 ≤ sint.Z n⌝ ∗ snapSaved γd id) }}

/-- The new spec claims less than the current one: the current spec implies it (its pre is the old pre
plus `⧖ T`, its premise stronger). So every proof over `specT` stays a proof over the axiom's current text:
the swap only narrows. -/
theorem SaveDBFrom_specT_of_spec (h : snap.Snapshotter.SaveDBFrom.spec (GF := GF) (hG := hG)) :
    snap.Snapshotter.SaveDBFrom.specT (GF := GF) (hG := hG) := by
  intro ss sd rd Src Pre Φ e r0 id D γd img Rm T hΦ
  iintro %Ψ ⟨Hss, Hdir, Hsr, Heof, Hsrc, #Himg, -⟩ HΨ
  iapply (h ss sd rd Src Pre Φ e r0 id D γd img Rm (fun t ht => (hΦ t ht).1)) $$
    [Hss Hdir Hsr Heof Hsrc] HΨ
  iframe
  iframe #

end spec

/-! ### The network contract (proved-side definitions): the receipt travels with the snapshot request -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open go_etcd_io.raft.v3 in
/-- DRAFT `snapSReq` with the receipt: one `T` bounding the txid of every complete image, and `⧖ T`. -/
def snapSReqT (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) (Pre Φ : List w8 → Prop) :
    IProp GF :=
  iprop(∃ (st : MsgSt) (bs : List w8) (sn : SnapshotM) (D : backend.Data) (T : Nat),
    ⌜MsgWireOk st bs ∧ MsgEnc st bs ∧ bs.length < 2 ^ 63 ∧ st.msg.To' = Rh.owner R.host ∧
      st.msg.Type' = MsgSnap ∧ st.snap = some sn ∧ st.resps = [] ∧
      (∀ x, Pre x → x <+: msgFrame bs ∨ msgFrame bs <+: x) ∧
      (∀ x, Φ x → ∃ t, x = msgFrame bs ++ t ∧ backend.boltImage t D ∧ backend.boltImageLeD t T)⌝ ∗
    ⧖ T ∗ □ Rh.γn.N.P st ∗ pipeDeposit Rh.γn.N γk st ∗ □ Rh.γn.N.img sn.Metadata'.Index' D)

instance snapSReqT_persistent (Rh : RaftHttp GF) (R : http.HReq) (γk : GName)
    (Pre Φ : List w8 → Prop) : Persistent (snapSReqT Rh R γk Pre Φ) := by
  unfold snapSReqT; infer_instance

open go_etcd_io.raft.v3 in
/-- DRAFT `netSnapBundle` with the receipt. -/
def netSnapBundleT (N : NetPayload GF) (ml : Loc) (rc : GoInterface) : IProp GF :=
  iprop(∃ (st : MsgSt) (sn : SnapshotM) (D : backend.Data) (T : Nat), msgOwn ml DFrac.discard st ∗
    msgSzC False ml st ∗
    (□ N.P st) ∗ N.O st ∗ ⌜st.msg.Type' = MsgSnap ∧ st.snap = some sn ∧ st.resps = []⌝ ∗
    ⧖ T ∗ backend.readerStreams rc (fun bs => backend.boltImage bs D ∧ backend.boltImageLeD bs T) ∗
    □ N.img sn.Metadata'.Index' D)

/-- The receiver's step (`snapshotHandler.ServeHTTP`): `snapSReqT`'s pure clause gives `specT`'s premise at
`r0 = msgFrame bs` (as today's `List.append_cancel_left`). -/
theorem snapSReqT_premise (Φ : List w8 → Prop) (bs : List w8) (D : backend.Data) (T : Nat)
    (HPhi : ∀ x, Φ x → ∃ t, x = msgFrame bs ++ t ∧ backend.boltImage t D ∧ backend.boltImageLeD t T) :
    ∀ t, Φ (msgFrame bs ++ t) → backend.boltImage t D ∧ backend.boltImageLeD t T := by
  intro t ht
  obtain ⟨t', he, hi⟩ := HPhi _ ht
  rw [List.append_cancel_left he]; exact hi

end defs

end EtcdGrove
end Perennial
