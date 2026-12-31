/-
**The watch server's cancel reasons are short, valid UTF-8 texts** (#81, the Watch reply bound, step W6, 2026-12-06;
`grpc/s14w/WATCH-PLAN.md` §3 (e2)). Lean-first (no Rocq counterpart).

`watch.go`'s refused creates send a control response whose `CancelReason` is the `Error()` of one of six error
variables: `rpctypes.ErrCompacted` (a negative start revision), mvcc's `ErrEmptyWatcherRange` (the watch refused),
and the four `ErrGRPC*` auth refusals (`ErrGRPCInvalidAuthToken`, `ErrGRPCAuthOldRevision`, `ErrGRPCUserEmpty`,
`ErrGRPCPermissionDenied`). Each one's `Error()` returns, on every call, a text of at most `EtcdPb.cancelReasonMax`
bytes, valid UTF-8, so that the response marshals (`v3rpc.reasonVar`; `v3rpc.watchReasons`), from the packages' facts: `ErrCompacted`'s description (an
`EtcdError`, whose `Error()` is its description), the `ErrGRPC*` errors' descriptions (`rpctypesMapVals`: a
`*status.Error`'s `Error()` is `"rpc error: code = <code> desc = <description>"`, `status.errMsg`) and the
`errors.New` text of `ErrEmptyWatcherRange` (`mvccInit`). `serverWatchStream.recvLoop` proves `ctrlP`'s bound
from them.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CancelReasonMax
public import Proof.google_golang_org.grpc.internal.status.ErrorMethods
public import Proof.google_golang_org.grpc.codes.CodeStr
public import Net.Proof.models_lab.pbcodec.Utf8Defs
public import Spec.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError__Error
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Base
public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.cache.v3

/-- Both branches at most `n` long. -/
theorem v3rpc.ite_length_le {α : Type} {p : Prop} [Decidable p] {a b : List α} {n : Nat}
    (ha : a.length ≤ n) (hb : b.length ≤ n) : (if p then a else b).length ≤ n := by
  split <;> assumption

/-- **`c.String()` has at most 27 bytes**: a code's name, or `Code(<at most 21 bytes>)`. -/
theorem codes.codeStr_length_le (c : w32) : (codes.codeStr c).length ≤ 27 := by
  have h := internal.strconv.fmtUint10_length_le (W64 (uint.Z c))
  have h' := internal.strconv.fmtUint10_length_le (-(W64 (uint.Z c)))
  unfold codes.codeStr
  repeat (refine v3rpc.ite_length_le (by decide) ?_)
  simp only [List.length_append, List.length_cons, List.length_nil]
  unfold internal.strconv.fmtInt
  split
  · simp only [List.length_cons]; omega
  · omega

/-- **`status.errMsg c m` is `m` and at most 53 more bytes.** -/
theorem status.errMsg_length_le (c : w32) (m : GoString) :
    (status.errMsg c m).length ≤ m.length + 53 := by
  have := codes.codeStr_length_le c
  unfold status.errMsg
  simp only [List.length_append]
  simp only [List.length] at *
  omega

/-- **ASCII text is valid UTF-8**, before any valid text. -/
theorem v3rpc.utf8Valid_ascii_append : ∀ (a m : List w8), (∀ b ∈ a, b.toNat < 0x80) →
    models_lab.pbcodec.utf8Valid m = true → models_lab.pbcodec.utf8Valid (a ++ m) = true
  | [], _, _, h => h
  | b :: a, m, ha, h => by
    rw [List.cons_append, models_lab.pbcodec.utf8Valid.eq_def]
    simp only [ha b (by simp), if_true]
    exact v3rpc.utf8Valid_ascii_append a m (fun x hx => ha x (by simp [hx])) h

/-- Both branches ASCII. -/
theorem v3rpc.ite_ascii {p : Prop} [Decidable p] {a b : List w8} (ha : ∀ x ∈ a, x.toNat < 0x80)
    (hb : ∀ x ∈ b, x.toNat < 0x80) : ∀ x ∈ (if p then a else b), x.toNat < 0x80 := by
  split <;> assumption

/-- **A decimal number is ASCII.** -/
theorem v3rpc.fmtUint10_ascii (n : w64) :
    ∀ x ∈ internal.strconv.fmtUint n (W64 10), x.toNat < 0x80 := by
  have hd : ∀ d : Fin 36, (internal.strconv.digitChar d.val).toNat < 0x80 := by decide +kernel
  intro x hx
  unfold internal.strconv.fmtUint at hx
  rw [dite_eq_left (by decide)] at hx
  obtain ⟨d, hm, rfl⟩ := List.mem_map.1 hx
  have hlt := internal.strconv.baseDigits_lt _ _ _ d hm
  have h10 : (W64 10).toNat = 10 := by decide
  exact hd ⟨d, by omega⟩

/-- **`c.String()` is ASCII.** -/
theorem codes.codeStr_ascii (c : w32) : ∀ x ∈ codes.codeStr c, x.toNat < 0x80 := by
  unfold codes.codeStr
  repeat (refine v3rpc.ite_ascii (by decide) ?_)
  intro x hx
  simp only [List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · revert x; decide
  · unfold internal.strconv.fmtInt at hx
    split at hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · decide
      · exact v3rpc.fmtUint10_ascii _ x hx
    · exact v3rpc.fmtUint10_ascii _ x hx
  · revert x; decide

/-- **`status.errMsg c m` is valid UTF-8 if `m` is.** -/
theorem status.errMsg_utf8 (c : w32) (m : GoString) (h : models_lab.pbcodec.utf8Valid m = true) :
    models_lab.pbcodec.utf8Valid (status.errMsg c m) = true := by
  unfold status.errMsg
  rw [List.append_assoc, List.append_assoc]
  refine v3rpc.utf8Valid_ascii_append _ _ (by decide) ?_
  refine v3rpc.utf8Valid_ascii_append _ _ (codes.codeStr_ascii c) ?_
  exact v3rpc.utf8Valid_ascii_append _ _ (by decide) h

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [rpctypes_sem : go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
variable [status_sem : google_golang_org.grpc.internal.status.Assumptions]
variable [codes_sem : google_golang_org.grpc.codes.Assumptions]
variable [fmt_sem : _root_.Perennial.fmt.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- **An error of description `m` has an `Error()` that returns, on every call, `m` and at most 53 more bytes**
(`descIs`'s cases): an `EtcdError`'s returns its description (`EtcdError.Error`), a `*status.Error`'s
`status.errMsg c m` (`status.errorMsgIs_Error`), any other error's `m` itself. -/
theorem v3rpc.descIs_msgLe
    (wp_EE : rpctypes.EtcdError.Error.spec (GF := GF) (hG := hG))
    (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (wp_CodeString : codes.Code.String.spec (GF := GF) (hG := hG))
    (e : GoInterfaceOk) (m : GoString) (hm8 : models_lab.pbcodec.utf8Valid m = true) :
    isPkgInit (PROP := IProp GF) pkg_id.fmt ∗
      isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.codes ⊢
      descIs (GoInterface.ok e) m -∗
        ∃ m' : GoString, errorMsgIs e m' ∗ ⌜m'.length ≤ m.length + 53 ∧ models_lab.pbcodec.utf8Valid m' = true⌝ := by
  iintro ⟨#Hf, #Hc⟩ #Hd
  iunfold descIs at Hd
  icases Hd with (%h | %h | ⟨%e', %h, (⟨-, #Hm⟩ | ⟨%s, %c, -, #Hg⟩)⟩)
  · exact absurd h.1 (by simp)
  · obtain ⟨x, hx, rfl⟩ := h
    cases hx
    iexists x.desc'
    isplitl
    · unfold errorMsgIs
      iintro !> %Φ HΦ
      wp_apply wp_EE
      iapply HΦ
    · ipureintro; exact ⟨by omega, hm8⟩
  · obtain ⟨he, -⟩ := h
    cases he
    iexists m
    iframe Hm
    ipureintro; exact ⟨by omega, hm8⟩
  · obtain ⟨he, -⟩ := h
    injection he with he
    subst he
    iunfold status.grpcStatusIs at Hg
    icases Hg with ⟨%hty, %l, %hv, #Hl, #Hs⟩
    obtain ⟨ty, v⟩ := e
    simp only at hty hv
    subst hty hv
    iexists status.errMsg c m
    isplitl
    · iapply status.errorMsgIs_Error wp_Sprintf wp_CodeString l s c m
      iframe #
    · ipureintro; exact ⟨status.errMsg_length_le c m, status.errMsg_utf8 c m hm8⟩

/-- **The package variable `g` holds an error whose `Error()` returns, on every call, a text of at most
`EtcdPb.cancelReasonMax` bytes, valid UTF-8** (persistent): what the watch server may put in a control response's
`CancelReason`. -/
def v3rpc.reasonVar (g : GoString) : IProp GF :=
  iprop(□ ∀ e : GoInterfaceOk, globalAddr g ↦□ GoInterface.ok e -∗
    ∃ m : GoString, errorMsgIs e m ∗ ⌜m.length ≤ EtcdPb.cancelReasonMax ∧ models_lab.pbcodec.utf8Valid m = true⌝)

instance v3rpc.reasonVar_persistent (g : GoString) : Persistent (v3rpc.reasonVar (GF := GF) g) := by
  unfold v3rpc.reasonVar; infer_instance

/-- A variable holding an error of description `m`, `m` at most 74 bytes, is a `reasonVar`. -/
theorem v3rpc.reasonVar_of_desc
    (wp_EE : rpctypes.EtcdError.Error.spec (GF := GF) (hG := hG))
    (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (wp_CodeString : codes.Code.String.spec (GF := GF) (hG := hG))
    (g m : GoString) (hm : m.length ≤ 74) (hm8 : models_lab.pbcodec.utf8Valid m = true) :
    isPkgInit (PROP := IProp GF) pkg_id.fmt ∗
      isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.codes ⊢
      (∃ e0 : GoInterfaceOk, globalAddr g ↦□ GoInterface.ok e0 ∗ descIs (GoInterface.ok e0) m) -∗
        v3rpc.reasonVar g := by
  iintro #Hp ⟨%e0, #Hg0, #Hd0⟩
  unfold v3rpc.reasonVar
  iintro !> %e #He
  icombine He Hg0 gives %h
  injection h with h
  subst h
  ihave ⟨%m', #Hm, %Hl⟩ := v3rpc.descIs_msgLe wp_EE wp_Sprintf wp_CodeString e m hm8 $$ Hp Hd0
  iexists m'
  iframe Hm
  ipureintro
  unfold EtcdPb.cancelReasonMax
  exact ⟨by omega, Hl.2⟩

/-- **The six error variables whose `Error()` the watch server puts in a refused create's `CancelReason` are
`reasonVar`s** (`watch.go`): `rpctypes.ErrCompacted`, the auth refusals `ErrGRPCInvalidAuthToken`,
`ErrGRPCAuthOldRevision`, `ErrGRPCUserEmpty`, `ErrGRPCPermissionDenied`, and mvcc's `ErrEmptyWatcherRange`. -/
theorem v3rpc.watchReasons
    (wp_EE : rpctypes.EtcdError.Error.spec (GF := GF) (hG := hG))
    (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (wp_CodeString : codes.Code.String.spec (GF := GF) (hG := hG)) :
    isPkgInit (PROP := IProp GF) pkg_id.fmt ∗
      isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.codes ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ⊢
      v3rpc.reasonVar go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrCompacted ∗
      v3rpc.reasonVar go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCInvalidAuthToken ∗
      v3rpc.reasonVar go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCAuthOldRevision ∗
      v3rpc.reasonVar go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCUserEmpty ∗
      v3rpc.reasonVar go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCPermissionDenied ∗
      v3rpc.reasonVar go_etcd_io.etcd.server.v3.storage.mvcc.ErrEmptyWatcherRange := by
  iintro ⟨#Hf, #Hc, #Hr, #Hmv⟩
  ihave Hri : (rpctypesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hr
  icases Hri with ⟨-, #HC, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HM, -, -, -⟩
  icases HM with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HUE, -, -, -, -, -, -, #HPD, -, -, -, #HIT, -, #HOR, -⟩
  ihave Hmi : (go_etcd_io.etcd.server.v3.storage.mvcc.mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hmv
  icases Hmi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HEW, -, -, -, -, -, -, -, -, -, -⟩
  have rv := v3rpc.reasonVar_of_desc (GF := GF) wp_EE wp_Sprintf wp_CodeString
  isplitl
  · icases HC with ⟨%e, #Hg, -, #Hd, -, -⟩
    iapply rv _ compactedDesc (by unfold compactedDesc; decide) (by unfold compactedDesc; decide) $$ [] [Hg Hd]
    · iframe #
    · iexists e; iframe #
  isplitl
  · icases HIT with ⟨%e, #Hg, -, #Hd, -⟩
    iapply rv _ go!"etcdserver: invalid auth token" (by decide) (by decide) $$ [] [Hg Hd]
    · iframe #
    · iexists e; iframe #
  isplitl
  · icases HOR with ⟨%e, #Hg, -, #Hd, -⟩
    iapply rv _ go!"etcdserver: revision of auth store is old" (by decide) (by decide) $$ [] [Hg Hd]
    · iframe #
    · iexists e; iframe #
  isplitl
  · icases HUE with ⟨%e, #Hg, -, #Hd, -⟩
    iapply rv _ go!"etcdserver: user name is empty" (by decide) (by decide) $$ [] [Hg Hd]
    · iframe #
    · iexists e; iframe #
  isplitl
  · icases HPD with ⟨%e, #Hg, -, #Hd, -⟩
    iapply rv _ go!"etcdserver: permission denied" (by decide) (by decide) $$ [] [Hg Hd]
    · iframe #
    · iexists e; iframe #
  · iunfold errorsNewVar at HEW
    icases HEW with ⟨%x, #Hg, #Hw⟩
    unfold v3rpc.reasonVar
    iintro !> %e #He
    icombine He Hg gives %h
    cases h
    iexists go!"mvcc: watcher range is empty"
    isplitl
    · unfold errorMsgIs
      iexact Hw
    · ipureintro; unfold EtcdPb.cancelReasonMax; exact ⟨by simp, by decide⟩

end proof

end EtcdGrove
end Perennial
