/- Lean-first (no Rocq counterpart).

The errors the transport returns are ones `fmt` formats (`errOk`): `errors.New` package variables
(go-chord's `errDecode`, `io.EOF`) and net's `*OpError`s (`resErr`, with `syscall`'s fact, as
`Net/Proof/net/http/ServeLoopLemmas.lean`'s `opError_argOk`).
-/
module

public import Chord.Proof.github_com.armon.go_chord.Defs
public import Net.Proof.net.OpErrorMsg
public import Perennial.Proof.io.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : github_com.armon.go_chord.Assumptions]

/-- An `errors.New` package variable's value is an `*errors.errorString` `fmt` can format. -/
theorem newVar_errOk (X msg : GoString) :
    errors.newVar (GF := GF) X msg ⊢
      ∃ x : Loc, globalAddr X ↦□ interface.mkOk (go.GoType.PointerType errors.errorString.ty) #x ∗
        errOk (GF := GF) (interface.mkOk (go.GoType.PointerType errors.errorString.ty) #x) := by
  iintro #Hv
  iunfold errors.newVar at Hv
  icases Hv with ⟨%x, #Hx, -, #HE⟩
  iexists x
  iframe Hx
  unfold errOk
  simp only [fmt.argOk, interface.mkOk]
  iright; ileft
  isplitl
  · rw [fmt.stringMethodSpec_unfold]
    imodintro
    iintro %Φ HΦ
    iapply HE
    inext
    iapply HΦ
  · ipureintro
    have h1 := (go.MethodSetIs.method_set_is
      (t := go.GoType.PointerType errors.errorString.ty) go!"Format")
    have h2 := (go.MethodSetIs.method_set_is
      (t := go.GoType.PointerType errors.errorString.ty) go!"Error")
    simp only [go.methodSetLookup] at h1 h2
    exact ⟨by simpa using h1, by simpa [fmt.noArgStringSig] using h2⟩

/-- **`errDecode`** (go-chord's package fact): a non-nil error `fmt` can format. -/
theorem errDecode_ok :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.armon.go_chord ⊢
      ∃ e : GoInterface, globalAddr errDecode ↦□ e ∗ ⌜e ≠ interface.nil⌝ ∗ errOk (GF := GF) e := by
  iintro #Hpkg
  ihave #Hv : (errors.newVar (GF := GF) errDecode go!"chord: malformed message") $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases newVar_errOk _ _ $$ Hv with ⟨%x, #Hx, #Hok⟩
  iexists _
  iframe Hx Hok
  ipureintro; intro h; cases h

/-- **`io.EOF`**'s value is a non-nil error `fmt` can format. -/
theorem eof_errOk (eof : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.io ∗ globalAddr io.EOF ↦□ eof ⊢
      ⌜eof ≠ interface.nil⌝ ∗ errOk (GF := GF) eof := by
  iintro ⟨#Hio, #Heof⟩
  ihave #Hv := io.eof_of_init $$ Hio
  icases newVar_errOk _ _ $$ Hv with ⟨%x, #Hx, #Hok⟩
  icombine Heof Hx gives %h
  subst h
  iframe Hok
  ipureintro; intro h; cases h

/-- **A net failure's error** (`resErr` of a failure) is a non-nil error `fmt` can format, once
`syscall` is initialized. -/
theorem resErr_errOk (k : NetErr) (op : GoString) (src addr : GoInterface) (ed : Option GoInterface)
    (nm : GoString → Prop) (err : GoInterface) (hed : net.edTyped ed) :
    net.resErr (GF := GF) (some k) op src addr ed nm err ∗ syscall.errnoOk (GF := GF) ⊢
      ⌜err ≠ interface.nil⌝ ∗ errOk (GF := GF) err := by
  iintro ⟨#HE, #Hsys⟩
  unfold net.resErr
  icases HE with ⟨%e, #Hop, #Hk, -, #Hs, #Ha⟩
  ihave #Hown := net.kindErr_netOwnErr k ed nm e hed $$ Hk
  icases net.opErr_opErrOk op src addr e err $$ [Hop Hown Hs Ha] with ⟨%pe, %v, %Herr, #Hpe, #Hok⟩
  · iframe Hop Hown Hs Ha
  subst Herr
  ihave #Hmsg := net.opErrOk_opErrMsgOk v $$ Hok
  isplitr
  · ipureintro; intro h; cases h
  unfold errOk
  simp only [fmt.argOk, interface.mkOk]
  iright; ileft
  isplitl
  · rw [fmt.stringMethodSpec_unfold]
    imodintro
    iintro %Φ HΦ
    iapply net.wp_OpError_Error $$ Hpe Hmsg Hsys
    inext
    iintro %msg -
    iapply HΦ
  · ipureintro
    have h1 := (go.MethodSetIs.method_set_is
      (t := go.GoType.PointerType net.OpError.ty) go!"Format")
    have h2 := (go.MethodSetIs.method_set_is
      (t := go.GoType.PointerType net.OpError.ty) go!"Error")
    simp only [go.methodSetLookup] at h1 h2
    exact ⟨by simpa using h1, by simpa [fmt.noArgStringSig] using h2⟩

/-- `Close`'s update (`close_au`), its outcome dropped (as `httpdriver`'s `close_true`). -/
theorem close_true (cn : Nat) (s : Bool) :
    connIs (Gg := hG.goose_globalGS) cn ⊢
      |={⊤,∅}=> ∃ st d, netEnd (extGlobalGS netExt (G := hG.goose_globalGS)) cn s st ∗
        netDir (extGlobalGS netExt (G := hG.goose_globalGS)) cn s d ∗
        ∀ res st' d', ⌜CloseOutcome st d res st' d'⌝ -∗
          netEnd (extGlobalGS netExt (G := hG.goose_globalGS)) cn s st' -∗
          netDir (extGlobalGS netExt (G := hG.goose_globalGS)) cn s d' ={∅,⊤}=∗
          (True : IProp GF) := by
  iintro #Hci
  imod close_au (Gg := hG.goose_globalGS) cn s $$ Hci with ⟨%st, %dd, Hst, Hd, Hk⟩
  imodintro
  iexists st, dd
  iframe Hst Hd
  iintro %res %st' %d' %Hco Hst' Hd'
  imod Hk $$ %res %st' %d' %Hco Hst' Hd' with -
  imodintro
  itrivial

/-- `buf[:k]` and `buf[k:]` together are `buf` (as `lib/remote`'s `buf_rejoin`). -/
theorem buf_rejoin (buf : GoSlice) (k : w64) (xs ys : List w8) (hx : xs.length = sint.nat k)
    (hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z buf.len) :
    slice.slice buf w8 (W64 0) k ↦* xs -∗ slice.slice buf w8 k buf.len ↦* ys -∗
      (buf ↦* (xs ++ ys) : IProp GF) := by
  iintro H1 H2
  iapply (ownSlice_trivial_slice buf (DFrac.own 1) (xs ++ ys)).2
  iapply ownSlice_combine k buf (DFrac.own 1) xs ys (W64 0) buf.len
    ⟨by rw [hx]; word, by decide, hk.1, hk.2⟩ $$ H1 H2

end laws

end github_com.armon.go_chord

end Perennial
