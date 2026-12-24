/-
**Wrappers of connections and listeners** (`Proof/net/ListenerOk.lean`'s contract): a type that embeds a `net.Conn` or a
`net.Listener` promotes its methods, so its value's method `m` does what the embedded value's does (`methodFwd ii' ii m`).
Each part of the contract is then the embedded value's (`connReadOk_fwd`, ...); a wrapper proves the parts it overrides.
Also: the errors `fmt.Errorf("...%w", err)` makes of such errors are such errors (`netErrOk_errorfWrap`).
-/
module

public import Proof.net.ListenerOk
public import Spec.fmt.ErrorfWraps
public import Proof.errors.NewVar

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

/-- The method set's entry for `m`, decided from goose's fact about the type. -/
macro "method_set" t:term:max m:term:max : tactic => `(tactic| (
  have h := go.MethodSetIs.method_set_is (t := $t) $m
  simp only [go.methodSetLookup] at h
  first | simpa using h | simpa [noArgStringSig] using h))

/-- `methodSet t !! m = none → _`, the method set having `m`. -/
macro "method_set_some" t:term:max m:term:max : tactic => `(tactic| (
  have h' := go.MethodSetIs.method_set_is (t := $t) $m
  simp only [go.methodSetLookup] at h'
  intro h
  rw [h] at h'
  simp at h'))

section fwd
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- The method `m` of `ii'` does what `ii`'s does (`ii'` embeds `ii` and promotes its method `m`). -/
def methodFwd (ii' ii : GoInterfaceOk) (m : GoString) : IProp GF :=
  iprop(□ ∀ (v : val) (Φ : val → IProp GF), ⌜v.isPanic = false⌝ -∗
    WP (App (Val #(methods ii.ty m ii.v)) (Val v)) {{ Φ }} -∗
    WP (App (Val #(methods ii'.ty m ii'.v)) (Val v)) {{ Φ }})

instance methodFwd_persistent (ii' ii : GoInterfaceOk) (m : GoString) :
    Persistent (methodFwd (GF := GF) ii' ii m) := by
  unfold methodFwd; infer_instance

theorem connReadOk_fwd (ii' ii : GoInterfaceOk) (S : Nat → IProp GF) (Rd : RdSt → List w8 → IProp GF) :
    methodFwd ii' ii go!"Read" ∗ connReadOk ii S Rd ⊢ connReadOk ii' S Rd := by
  unfold methodFwd connReadOk
  iintro ⟨#Hf, #H⟩ !> %k %e %R %p %xs !> %Φ HP HΦ
  iapply Hf $$ %_ %_ %(isPanic_intoVal _)
  iapply H $$ %k %e %R %p %xs HP HΦ

theorem connWriteOk_fwd (ii' ii : GoInterfaceOk) (cn : Nat) (Q : Proto GF) :
    methodFwd ii' ii go!"Write" ∗ connWriteOk ii cn Q ⊢ connWriteOk ii' cn Q := by
  unfold methodFwd connWriteOk
  iintro ⟨#Hf, #H⟩ !> %W %p %dq %xs !> %Φ HP HΦ
  iapply Hf $$ %_ %_ %(isPanic_intoVal _)
  iapply H $$ %W %p %dq %xs HP HΦ

theorem errMethodOk_fwd (ii' ii : GoInterfaceOk) (m : GoString) (R : IProp GF) :
    methodFwd ii' ii m ∗ errMethodOk ii m R ⊢ errMethodOk ii' m R := by
  unfold methodFwd errMethodOk
  iintro ⟨#Hf, #H⟩ !> !> %Φ HP HΦ
  iapply Hf $$ %_ %_ %(isPanic_intoVal _)
  iapply H $$ HP HΦ

theorem deadlineMethodOk_fwd (ii' ii : GoInterfaceOk) (m : GoString) :
    methodFwd ii' ii m ∗ deadlineMethodOk ii m ⊢ deadlineMethodOk (GF := GF) ii' m := by
  unfold methodFwd deadlineMethodOk
  iintro ⟨#Hf, #H⟩ !> %tm !> %Φ HP HΦ
  iapply Hf $$ %_ %_ %(isPanic_intoVal _)
  iapply H $$ %tm HP HΦ

theorem rdlMethodOk_fwd (ii' ii : GoInterfaceOk) (D : Nat → IProp GF) (m : GoString) :
    methodFwd ii' ii m ∗ rdlMethodOk ii D m ⊢ rdlMethodOk (GF := GF) ii' D m := by
  unfold methodFwd rdlMethodOk
  iintro ⟨#Hf, #H⟩ !> %k %tm !> %Φ HP HΦ
  iapply Hf $$ %_ %_ %(isPanic_intoVal _)
  iapply H $$ %k %tm HP HΦ

theorem addrMethodOk_fwd (ii' ii : GoInterfaceOk) (m : GoString) :
    methodFwd ii' ii m ∗ addrMethodOk ii m ⊢ addrMethodOk (GF := GF) ii' m := by
  unfold methodFwd addrMethodOk
  iintro ⟨#Hf, ⟨%x, #Hx, #H⟩⟩
  iexists x
  iframe Hx
  iintro !> !> %Φ HP HΦ
  iapply Hf $$ %_ %_ %(isPanic_intoVal _)
  iapply H $$ HP HΦ

theorem connAddrsOk_fwd (ii' ii : GoInterfaceOk) (cn : Nat) :
    methodFwd ii' ii go!"LocalAddr" ∗ methodFwd ii' ii go!"RemoteAddr" ∗ connAddrsOk ii cn ⊢
      connAddrsOk (GF := GF) ii' cn := by
  unfold methodFwd connAddrsOk
  iintro ⟨#F1, #F2, ⟨%t, %a, %la, %ra, #Hc, #Hl, #Hr, #H1, #H2⟩⟩
  iexists t, a, la, ra
  iframe Hc Hl Hr
  isplit
  · iintro !> !> %Φ HP HΦ
    iapply F1 $$ %_ %_ %(isPanic_intoVal _)
    iapply H1 $$ HP HΦ
  · iintro !> !> %Φ HP HΦ
    iapply F2 $$ %_ %_ %(isPanic_intoVal _)
    iapply H2 $$ HP HΦ

theorem connPromoted_fwd (ii' ii : GoInterfaceOk) (cn : Nat) (m : GoString)
    (h : methodSet ii.ty !! m = none → methodSet ii'.ty !! m = none) :
    methodFwd ii' ii m ∗ connPromoted ii cn m ⊢ connPromoted (GF := GF) ii' cn m := by
  unfold methodFwd connPromoted
  iintro ⟨#Hf, H⟩
  icases H with (%hn | ⟨%t, %a, %la, %ra, #Hc, #H⟩)
  · ileft; ipureintro; exact h hn
  · iright
    iexists t, a, la, ra
    iframe Hc
    iintro !> %v %Φ %hv HW
    iapply Hf $$ %_ %_ %hv
    iapply H $$ %_ %_ %hv HW

/-- A connection of a type with none of the optional methods. -/
theorem connOptOk_none (ii : GoInterfaceOk) (cn : Nat)
    (h : ∀ m ∈ [go!"CloseWrite", go!"ReadFrom", go!"WriteTo", go!"SyscallConn", go!"ConnectionState",
      go!"HandshakeContext", go!"ReadOnReady", go!"PassServerTransport"], methodSet ii.ty !! m = none)
    (ht : ii.ty ≠ go.GoType.PointerType crypto.tls.Conn.ty) :
    ⊢ connOptOk (GF := GF) ii cn := by
  unfold connOptOk connPromoted
  isplit
  · ileft; ipureintro; exact h _ (by simp)
  isplit
  · ileft; ipureintro; exact h _ (by simp)
  isplit
  · ileft; ipureintro; exact h _ (by simp)
  isplit
  · ileft; ipureintro; exact h _ (by simp)
  isplit
  · ileft; ipureintro; exact h _ (by simp)
  ipureintro
  exact ⟨h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp), ht⟩

/-- What the methods a `net.Conn` wrapper always promotes give: all of the contract but `Read`, `Write`, `Close` and the
optional methods. -/
theorem connMethodsOk_fwd (ii' ii : GoInterfaceOk) (cn : Nat) (P Q : Proto GF) (D S : Nat → IProp GF)
    (Rd Rd' : RdSt → List w8 → IProp GF) :
    connMethodsOk ii cn P Q D S Rd ∗
      (methodFwd ii' ii go!"SetDeadline" ∗ methodFwd ii' ii go!"SetReadDeadline" ∗ methodFwd ii' ii go!"SetWriteDeadline" ∗
        methodFwd ii' ii go!"LocalAddr" ∗ methodFwd ii' ii go!"RemoteAddr") ∗
      connReadOk ii' S Rd' ∗ connReadLaw cn P Rd' ∗ connWriteOk ii' cn Q ∗
      errMethodOk ii' go!"Close" (endClosedLb (Gg := hG.goose_globalGS) cn true) ∗ connOptOk ii' cn ⊢
      connMethodsOk ii' cn P Q D S Rd' := by
  unfold connMethodsOk
  iintro ⟨⟨#HD, -, -, -, -, #D1, #D2, #D3, #A, -⟩, ⟨#F1, #F2, #F3, #F4, #F5⟩, #HR, #HL, #HW, #HC, #HO⟩
  iframe HD HR HL HW HC HO
  isplit
  · iapply rdlMethodOk_fwd $$ [$F1 $D1]
  isplit
  · iapply rdlMethodOk_fwd $$ [$F2 $D2]
  isplit
  · iapply deadlineMethodOk_fwd $$ [$F3 $D3]
  iapply connAddrsOk_fwd $$ [$F4 $F5 $A]

/-- What a listener wrapper that promotes `Close` and `Addr` has, its value comparable. (It embeds a `net.Listener`, so it
does not promote the wrapped value's `SyscallConn`.) -/
theorem lisSharedOk_fwd (ii' ii : GoInterfaceOk) (h : methodSet ii'.ty !! go!"ServeConnFunc" = none)
    (h' : methodSet ii'.ty !! go!"SyscallConn" = none) :
    lisSharedOk ii ∗ methodFwd ii' ii go!"Close" ∗ methodFwd ii' ii go!"Addr" ∗
      (□ ∀ Φ : val → IProp GF, Φ #true -∗
        WP (App (Val (GoInstruction (GoOp GoEquals net.Listener.ty)))
          (Val (PairV #(GoInterface.ok ii') #(GoInterface.ok ii')))) {{ Φ }}) ⊢
      lisSharedOk (GF := GF) ii' := by
  unfold lisSharedOk
  iintro ⟨⟨#HC, #HA, -, -⟩, #F1, #F2, #HE⟩
  iframe HE
  isplit
  · iapply errMethodOk_fwd $$ [$F1 $HC]
  isplit
  · iapply addrMethodOk_fwd $$ [$F2 $HA]
  · ipureintro; exact ⟨h, Or.inl h'⟩

/-- `fmt.Errorf("...%w", inner)`'s error (`fmt.ErrorfWraps.spec`'s post) is an error of a listener or a connection: a
`*fmt.wrapError`, which has neither `Timeout` nor `Temporary` (so http's and grpc's accept loops do not take it for a
temporary one). -/
theorem netErrOk_wrapsTo [fmt.Assumptions] (ii : GoInterfaceOk) (inner : GoInterface) :
    errOk ii ∗ fmt.wrapsTo ii inner ⊢ netErrOk (GF := GF) (GoInterface.ok ii) := by
  iintro ⟨#He, #Hw⟩
  ihave #Hf := (errOk_iff (GF := GF) ii).1 $$ He
  iunfold fmt.wrapsTo at Hw
  icases Hw with ⟨%l, %h, -⟩
  subst h
  unfold netErrOk
  iexists _
  iframe Hf
  isplit
  · ipureintro
    refine ⟨rfl, ?_⟩
    intro ii T h _
    cases h
    exact ⟨l, rfl⟩
  isplit
  · unfold boolMethodOk; ileft; ipureintro
    method_set (go.GoType.PointerType fmt.wrapError.ty) go!"Timeout"
  isplit
  · unfold boolMethodOk; ileft; ipureintro
    method_set (go.GoType.PointerType fmt.wrapError.ty) go!"Temporary"
  iintro %h
  exfalso
  unfold fmt.wrapError.ty net.OpError.ty at h
  cases h

/-- `errors.New`'s error (`errorsNewVar`'s, of a package variable) is an error of a listener or a connection. -/
theorem netErrOk_newVar [errors.Assumptions] (X msg : GoString) :
    errorsNewVar X msg ⊢ ∃ e : GoInterface, globalAddr X ↦□ e ∗ netErrOk (GF := GF) e := by
  unfold errorsNewVar
  iintro ⟨%x, #Hx, #Hwp⟩
  iexists _
  iframe Hx
  unfold netErrOk
  iexists ⟨go.GoType.PointerType errors.errorString.ty, #x⟩
  isplit
  · ipureintro
    refine ⟨rfl, ?_⟩
    intro ii T h _
    cases h
    exact ⟨x, rfl⟩
  isplit
  · simp only [interface.mkOk, fmtErrorOk]
    isplit
    · ipureintro
      constructor
      · method_set (go.GoType.PointerType errors.errorString.ty) go!"Format"
      · method_set (go.GoType.PointerType errors.errorString.ty) go!"Error"
    rw [fmt.stringMethodSpec_unfold]
    iintro !> %Φ HΦ
    iapply Hwp
    inext
    iapply HΦ
  isplit
  · unfold boolMethodOk; ileft; ipureintro
    method_set (go.GoType.PointerType errors.errorString.ty) go!"Timeout"
  isplit
  · unfold boolMethodOk; ileft; ipureintro
    method_set (go.GoType.PointerType errors.errorString.ty) go!"Temporary"
  iintro %h
  exfalso
  unfold errors.errorString.ty net.OpError.ty at h
  cases h

end fwd

/-- `methodFwd` of a promoted method of the type `t`: a step into the method of the embedded value. -/
macro "method_fwd" t:term:max : tactic => `(tactic| (
  iunfold methodFwd
  iintro !> %v %Φ %hv H
  rw [method_unfold (t := $t)]
  wp_auto
  iexact H))

end EtcdGrove
end Perennial
