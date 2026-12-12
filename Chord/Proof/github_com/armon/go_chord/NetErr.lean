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

/-- **An `*OpError` net made** (its `Err` one of net's own, its addresses `nil` or net's) is a
non-nil error `fmt` can format, once `syscall` is initialized. -/
theorem opErr_errOk (op : GoString) (src addr e err : GoInterface) :
    net.opErr (GF := GF) op src addr e err ∗ net.netOwnErr e ∗ net.addrOrNil src ∗
      net.addrOrNil addr ∗ syscall.errnoOk (GF := GF) ⊢
      ⌜err ≠ interface.nil⌝ ∗ errOk (GF := GF) err := by
  iintro ⟨#Hop, #Hown, #Hs, #Ha, #Hsys⟩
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
  iapply opErr_errOk op src addr e err $$ [Hop Hown Hs Ha Hsys]
  iframe Hop Hown Hs Ha Hsys

/-- **A failed dial's error** (`net.DialTimeout.spec`'s): a non-nil error `fmt` can format. -/
theorem dialErr_errOk (et ed err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.net ∗ globalAddr net.errTimeout ↦□ et ∗
      isPkgInit (PROP := IProp GF) pkg_id.internal.poll ∗
      globalAddr internal.poll.ErrDeadlineExceeded ↦□ ed ∗
      (∃ x e, net.netAddr x ∗ net.opErr go!"dial" interface.nil x e err ∗
        (net.sysErr (fun _ => True) e ∨ ⌜e = et ∨ e = ed⌝)) ⊢
      ⌜err ≠ interface.nil⌝ ∗ errOk (GF := GF) err := by
  iintro ⟨#Hn, #Het, #Hpoll, #Hed, %x, %e, #Hx, #Hop, #He⟩
  ihave #Hsys := net.errnoOk_of_poll $$ Hpoll
  ihave %Hedt := net.edTyped_of_poll ed $$ [Hpoll Hed]
  · iframe Hpoll Hed
  ihave #Hni : (net.isInit (GF := GF)) $$ []
  · iapply isPkgInit_access $$ Hn
  icases Hni with ⟨-, -, %p, #Hp⟩
  icombine Het Hp gives %hEt
  ihave #Hown : net.netOwnErr (GF := GF) e $$ []
  · unfold net.netOwnErr
    icases He with (#Hs | %Heq)
    · iright; iright; iright; iexact Hs
    · rcases Heq with h | h
      · iright; iright; ileft; iexists p; ipureintro; rw [h, hEt]
      · obtain ⟨q, hq⟩ := Hedt ed rfl
        iright; ileft; iexists q; ipureintro; rw [h, hq]
  iapply opErr_errOk go!"dial" interface.nil x e err $$ [Hop Hown Hx Hsys]
  iframe Hop Hown Hsys
  isplitl
  · iapply net.addrOrNil_nil
  · iapply net.addrOrNil_addr $$ Hx

/-- **An `fmt.Errorf` error** is one `fmt` can format. -/
theorem errorfErr_errOk (format : GoString) (xs : List GoInterface) (s : GoString)
    (err : GoInterfaceOk) :
    fmt.errorfErr (GF := GF) format xs s err ⊢ errOk (GF := GF) (interface.ok err) := by
  unfold fmt.errorfErr
  iintro ⟨%Hp, #HE, -⟩
  unfold errOk
  simp only [fmt.argOk]
  iright; ileft
  isplitl
  · rw [fmt.stringMethodSpec_unfold]
    imodintro
    iintro %Φ HΦ
    iapply HE
    inext
    iapply HΦ
  · ipureintro
    exact ⟨Hp.2.1, Hp.2.2.1⟩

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

/-- `DialTimeout`'s update for a chord address: a dialed connection's dialer end, its tokens at the
start (`dial_au`, the fresh marker dropped). -/
theorem dial_chord (ok : VnodeV → Prop) (a : GoString) :
    chordAddr (Gg := hG.goose_globalGS) ok a ⊢
      |={⊤,∅}=> ∃ S, netPend (extGlobalGS netExt (G := hG.goose_globalGS)) a S ∗
        ∀ cn, ⌜cn ∉ S⌝ -∗ netPend (extGlobalGS netExt (G := hG.goose_globalGS)) a (S ∪ {[cn]}) -∗
          netConnAt (extGlobalGS netExt (G := hG.goose_globalGS)) cn a -∗
          netFresh (extGlobalGS netExt (G := hG.goose_globalGS)) cn true -∗
          ((netFresh (extGlobalGS netExt (G := hG.goose_globalGS)) cn false ={∅,⊤}=∗
              connEnd (Gg := hG.goose_globalGS) cn false (reqProto ok) (repProto ok) [] []) ∧
           (netEnd (extGlobalGS netExt (G := hG.goose_globalGS)) cn false
              { NetEnd.fresh with closed := true } -∗
            netDir (extGlobalGS netExt (G := hG.goose_globalGS)) cn false ⟨[], .fin⟩ ={∅,⊤}=∗
              (True : IProp GF))) := by
  unfold chordAddr
  iintro #Ha
  imod dial_au (Gg := hG.goose_globalGS) a (reqProto ok) (repProto ok) $$ Ha with ⟨%S, Hp, Hk⟩
  imodintro
  iexists S
  iframe Hp
  iintro %cn %HcS Hp #Hat Hfa
  ispecialize Hk $$ %cn %HcS Hp Hat Hfa
  isplit
  · icases Hk with ⟨Hk, -⟩
    iintro Hfd
    imod Hk $$ Hfd with ⟨Hc, -⟩
    imodintro
    iexact Hc
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

/-- A socket option's update (`sockopt_au`), its outcome dropped. -/
theorem sockopt_true (cn : Nat) (s : Bool) (v : Option Bool) :
    connIs (Gg := hG.goose_globalGS) cn ⊢
      |={⊤,∅}=> ∃ st, netEnd (extGlobalGS netExt (G := hG.goose_globalGS)) cn s st ∗
        ∀ res, ⌜SockOptOutcome st v res⌝ -∗
          netEnd (extGlobalGS netExt (G := hG.goose_globalGS)) cn s st ={∅,⊤}=∗ (True : IProp GF) := by
  iintro #Hci
  imod sockopt_au (Gg := hG.goose_globalGS) cn s v $$ Hci with ⟨%st, Hst, Hk⟩
  imodintro
  iexists st
  iframe Hst
  iintro %res %Hc Hst
  imod Hk $$ %res %Hc Hst with -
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
