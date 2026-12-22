/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/CheckRegistry__runHealthChecks.lean`. Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry__runHealthChecks
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.recordMetrics
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Build
public import Perennial.Spec.fmt.Fprintf
public import Perennial.Spec.bytes.Buffer__Write
public import Perennial.Spec.bytes.Buffer__String

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

attribute [-instance] pure_wp_slice_for_range

/-- One more check's outcome, on the verdict of those before it. -/
private theorem healthAll_snoc (V : GoString → Bool → IProp GF) (ks : List GoString) (k : GoString) :
    □ etcdhttp.healthAll V (· ∈ ks) true ∗ □ V k true ⊢ □ etcdhttp.healthAll V (· ∈ ks ++ [k]) true := by
  unfold etcdhttp.healthAll
  simp only [↓reduceIte]
  iintro ⟨#H, #Hk⟩ !> !> %k' %hk'
  rcases List.mem_append.1 hk' with h | h
  · iapply H; ipureintro; exact h
  · rw [List.mem_singleton] at h; subst h; iexact Hk

private theorem healthAll_fail (V : GoString → Bool → IProp GF) (S : GoString → Prop) (k : GoString) (hk : S k) :
    □ V k false ⊢ □ etcdhttp.healthAll V S false := by
  unfold etcdhttp.healthAll
  simp only [Bool.false_eq_true, ↓reduceIte]
  iintro #Hk !>
  iexists k
  iframe Hk
  ipureintro; exact hk

private theorem healthAll_mono (V : GoString → Bool → IProp GF) (S S' : GoString → Prop) (h : ∀ k, S k → S' k) :
    □ etcdhttp.healthAll V S false ⊢ □ etcdhttp.healthAll V S' false := by
  unfold etcdhttp.healthAll
  simp only [Bool.false_eq_true, ↓reduceIte]
  iintro #H !>
  icases H with ⟨%k, %hk, #Hk⟩
  iexists k
  iframe Hk
  ipureintro; exact h k hk

/-- `fmt`'s arguments of the failure line: the name, and an error whose `Error()` returns. -/
private theorem failArgs (name : GoString) (err : GoInterface) :
    http.errStrOk (GF := GF) err ⊢ _root_.Perennial.fmt.argsOk _root_.Perennial.fmt.methodVerbs
      go!"[-]%s failed: %v\n" [interface.mkOk go.string #name, err] := by
  iintro #He
  iapply (_root_.Perennial.fmt.argsOk_intro (ds := [⟨W8 115, false⟩, ⟨W8 118, false⟩]) (by rfl))
  unfold _root_.Perennial.fmt.argsOkAt _root_.Perennial.fmt.argsOkAt _root_.Perennial.fmt.argsOkAt
  isplitl
  · unfold _root_.Perennial.fmt.argOkAt
    ileft
    ipureintro
    exact (_root_.Perennial.fmt.ArgsWf.cons_string name _ .nil) _ (List.mem_singleton.2 rfl)
  isplitl
  · iunfold http.errStrOk at He
    icases He with (%h | ⟨%ei, %h, #HE, -, %hm⟩)
    · subst h; unfold _root_.Perennial.fmt.argOkAt; itrivial
    subst h
    unfold _root_.Perennial.fmt.argOkAt
    iright; iright; ileft
    isplitr
    · ipureintro; exact ⟨by decide, rfl, fun h => by cases h⟩
    unfold _root_.Perennial.fmt.argOk
    iright; ileft
    isplitr
    · rw [_root_.Perennial.fmt.stringMethodSpec_unfold]; iexact HE
    · ipureintro; exact hm
  · itrivial

set_option maxHeartbeats 4000000 in
theorem etcdhttp.CheckRegistry.runHealthChecks.wp_proof
    (hRec : etcdhttp.recordMetrics.spec (GF := GF) (hG := hG))
    (hWrite : bytes.Buffer.Write.spec (GF := GF) (hG := hG))
    (hBufString : bytes.Buffer.String.spec (GF := GF) (hG := hG))
    (hFprintf : fmt.Fprintf.spec (GF := GF) (hG := hG)) :
    etcdhttp.CheckRegistry.runHealthChecks.spec (GF := GF) (hG := hG) := by
  intro Rs V γk reg ct m ctx sl ks dq hks
  wp_start as ⟨#Hreg, #Hctx, Hsl, HRs⟩
  iunfold etcdhttp.healthRegOk at Hreg
  icases Hreg with ⟨%mp, #Hct, #Hmpf, #Hm, %Hnames, #Hchk⟩
  obtain ⟨Hctok, Hkok⟩ := Hnames
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  wp_auto
  ihave Hb := bytes.ownBuffer_new individualCheckOutput_ptr $$ individualCheckOutput
  ipersist reg
  ipersist ctx
  wp_apply (membership.wp_slice_for_range_ro (V := GoString) _ sl ks dq _
    (fun i => iprop(∃ (x : GoString) (bs : List w8) (st : GoString), checkName_ptr ↦ x ∗
      h_ptr ↦ ({ Reason' := go!"", Status' := st } : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HealthStatus) ∗
      bytes.ownBuffer individualCheckOutput_ptr bs ∗ Rs ∗
      etcdhttp.healthVerdict (etcdhttp.healthAll (V γk) (· ∈ ks.take i)) st))) $$ Hsl [checkName h Hb HRs]
  · iexists _, _, _
    iframe checkName h Hb HRs
    iunfold etcdhttp.healthVerdict
    ileft
    isplitr
    · ipureintro; rfl
    unfold etcdhttp.healthAll
    simp only [↓reduceIte]
    iintro !> !> %k %hk
    simp at hk
  · imodintro
    iintro %i %k %hx ⟨%x0, %bs, %st, Hcn, Hh, Hb, HRs, #Hv⟩ Hsl
    have hkm : k ∈ ks := List.mem_of_getElem? hx
    have hk := hks k hkm
    have hkn := Hkok k hk
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hk
    have htake : ks.take (i + 1) = ks.take i ++ [k] := by rw [List.take_add_one, hx]; rfl
    wp_auto
    wp_apply (wp_map_lookup2 (K := GoString) (V := GoFunc) go.string) $$ Hm as -
    rw [hf]
    simp only [Option.getD_some, Option.isSome_some, decide_true]
    wp_auto
    wp_bind (App (Val #f) (Val _))
    ihave #Hf := Hchk $$ %k %f %hf
    iunfold etcdhttp.healthCheckOk at Hf
    iapply Hf $$ %γk %ctx %_ Hctx HRs
    iintro %err HRs Herr
    wp_auto
    icases Herr with (⟨%herr, #HV⟩ | ⟨%herr, #Hes, #HV⟩)
    · subst herr
      wp_auto
      wp_apply wp_slice_literal (V := GoInterface)
      isplitr
      · ipureintro; rfl
      iintro %asl ⟨Hasl, -⟩
      wp_apply hFprintf _ _ _ _ _ (bytes.ownBuffer individualCheckOutput_ptr bs)
          (fun s n err => iprop(⌜n = W64 (s.length : Int) ∧ err = interface.nil⌝ ∗
            bytes.ownBuffer individualCheckOutput_ptr (bs ++ s))) $$ [Hasl Hb]
        as %n1 %e1 ⟨-, %s1, -, -, Hb⟩
      · iframe #; iframe Hasl Hb
        isplitr
        · iapply (_root_.Perennial.fmt.argsOk_of_argsWf (.cons_string _ _ .nil))
        iexists _
        isplitr
        · ipureintro; rfl
        iapply bytes.Buffer.writeSpec hWrite
      (try wp_auto)
      wp_apply hRec ct k go!"success" Hctok.utf8 hkn.utf8 (etcdhttp.healthNameOk.utf8 (by decide))
      (try wp_auto)
      isplitr
      · ipureintro; rfl
      iframe Hsl
      iexists _, _, _
      iframe Hcn Hh Hb HRs
      rw [htake]
      iunfold etcdhttp.healthVerdict at Hv
      iunfold etcdhttp.healthVerdict
      icases Hv with (⟨%hst, #Hv⟩ | ⟨%hst, #Hv⟩)
      · ileft
        isplitr
        · ipureintro; exact hst
        iapply healthAll_snoc
        iframe #
      · iright
        isplitr
        · ipureintro; exact hst
        iapply healthAll_mono (V γk) (· ∈ ks.take i) _ (fun k' h => List.mem_append_left _ h)
        iexact Hv
    · cases err with
      | nil => exact absurd rfl herr
      | ok ei =>
      wp_auto
      wp_apply wp_slice_literal (V := GoInterface)
      isplitr
      · ipureintro; rfl
      iintro %asl ⟨Hasl, -⟩
      wp_apply hFprintf _ _ _ _ _ (bytes.ownBuffer individualCheckOutput_ptr bs)
          (fun s n err => iprop(⌜n = W64 (s.length : Int) ∧ err = interface.nil⌝ ∗
            bytes.ownBuffer individualCheckOutput_ptr (bs ++ s))) $$ [Hasl Hb]
        as %n1 %e1 ⟨-, %s1, -, -, Hb⟩
      · iframe #; iframe Hasl Hb
        isplitr
        · simp only [show sint.nat (W64 (0 + 1)) = 1 by rfl, List.set_cons_succ, List.set_cons_zero]
          iapply failArgs $$ Hes
        iexists _
        isplitr
        · ipureintro; rfl
        iapply bytes.Buffer.writeSpec hWrite
      unfold go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HealthStatusError
      wp_auto
      wp_apply hRec ct k go!"error" Hctok.utf8 hkn.utf8 (etcdhttp.healthNameOk.utf8 (by decide))
      (try wp_auto)
      isplitr
      · ipureintro; rfl
      iframe Hsl
      iexists _, _, _
      iframe Hcn Hh Hb HRs
      rw [htake]
      iunfold etcdhttp.healthVerdict
      iright
      isplitr
      · ipureintro; rfl
      iapply healthAll_fail (V γk) _ k (List.mem_append_right _ (List.mem_singleton.2 rfl))
      iexact HV
  iintro ⟨%x0, %bs, %st, Hcn, Hh, Hb, HRs, #Hv⟩ Hsl
  rw [List.take_length]
  wp_auto
  wp_apply hBufString $$ Hb as Hb
  iapply HΦ
  iframe Hsl HRs
  iexact Hv

end proof

end EtcdGrove
end Perennial
