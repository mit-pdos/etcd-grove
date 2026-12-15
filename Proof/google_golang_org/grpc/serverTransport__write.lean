/-
The proof of `grpc.serverTransport.write` (`Spec/google_golang_org/grpc/serverTransport__write.lean`):
under `t.wmu`, the caller's update and the lock's contents give the `Write`'s accessor
(`srvWire_acc`); a failed `Write` closes the connection there (`close_closed_au`: the end is closed,
so the lock invariant takes whatever was written); the error is a `connectionError` of
`fmt.Sprintf("transport: %v", err)`, the `*OpError`'s `Error()` (`_root_.Perennial.net.resErr_errStr`).
-/
module

public import Spec.google_golang_org.grpc.serverTransport__write
public import Net.Spec.net.Conn__Write
public import Net.Spec.net.Conn__Close
public import Net.Proof.net.OpErrorMsg
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Perennial.Spec.fmt.Sprintf
public import Proof.fmt.SprintfPure

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σs : NetSlotGS]
variable [package_sem : google_golang_org.grpc.Assumptions] [net_sem : net.Assumptions]

/-- An `*OpError`'s methods `fmt` looks for: `Error`, no `Format`. -/
theorem opError_fmt :
    methodSet (go.GoType.PointerType net.OpError.ty) !! go!"Format" = none ∧
    methodSet (go.GoType.PointerType net.OpError.ty) !! go!"Error" =
      some _root_.Perennial.fmt.noArgStringSig := by
  constructor
  · have h := go.MethodSetIs.method_set_is (t := go.GoType.PointerType net.OpError.ty) go!"Format"
    simpa [go.methodSetLookup] using h
  · have h := go.MethodSetIs.method_set_is (t := go.GoType.PointerType net.OpError.ty) go!"Error"
    simpa [go.methodSetLookup, _root_.Perennial.fmt.noArgStringSig] using h

theorem grpc.serverTransport.write.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_Write : net.Conn.Write.spec (GF := GF) (hG := hG))
    (wp_Close : net.Conn.Close.spec (GF := GF) (hG := hG))
    (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG)) :
    grpc.serverTransport.write.spec (GF := GF) (hG := hG) := by
  intro t Svc Ps sc γ b dq f Q
  wp_start as ⟨#Ht, Hb, %hwf, HU⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  iunfold srvTransIs at Ht
  icases Ht with ⟨%dch, %γd, #Hconn, #Hca, #Hcis, #Hpeer, #Hmx, #Hsh, #Hdone, #Hbc, #Hwmu, #Hmu⟩
  ihave #Hpoll := _root_.Perennial.net.connAt_poll _ _ _ _ _ _ $$ Hca
  ihave ⟨%edl, #Hed⟩ := internal.poll.errDeadlineExceeded_of_pkgInit $$ Hpoll
  ihave #Hsys := _root_.Perennial.net.connAt_errnoOk _ _ _ _ _ _ $$ Hca
  (try wp_auto)
  icases Hwmu with ⟨%γHwmu, #Hwmu⟩
  wp_apply wp_Lock $$ [$Hwmu] as ⟨Hlk, HR⟩
  iunfold srvWireLk at HR
  icases HR with ⟨%W, %dn, Hsend, Hdn, Hwire⟩
  imod srvWire_acc Svc Ps sc.cn γ W dn f Q hwf $$ [Hsend Hdn Hwire HU]
    with ⟨HQ, Hsend, #Hacc, Hre⟩
  · iframe
  (try wp_auto)
  wp_apply wp_Write sc.c sc.cn true sc.a sc.la sc.ra b (srvFrameBytes f) dq
      (interface.mkOk (go.GoType.PointerType internal.poll.DeadlineExceededError.ty) #edl)
      (writeP (Gg := hG.goose_globalGS) sc.cn true Ps W)
      $$ [Hb Hsend] as %nw %werr ⟨%wr, %res, Htok, Hb, %Hwr, #HE⟩
  · iframe Hb
    iframe #
    iapply writeP_init $$ Hsend
  icases _root_.Perennial.net.resErr_netErr _ _ _ _ _ _ _ $$ HE with %Hne
  obtain ⟨-, -, hnone, -⟩ := Hwr
  cases res with
  | none =>
    have := Hne.1 rfl
    subst this
    (try wp_auto)
    ihave Hinv := Hre $$ %wr %none Htok %hnone
    wp_apply wp_Unlock $$ [$Hwmu $Hlk Hinv]
    · inext
      iapply (and_elim_l (PROP := IProp GF)) $$ Hinv
      ipureintro; rfl
    (try wp_auto)
    iapply HΦ
    iframe Hb HQ
    ipureintro; exact .inl rfl
  | some k =>
    obtain ⟨pe, rfl⟩ := Hne.2 (by simp)
    (try wp_auto)
    wp_apply wp_Close sc.c sc.cn true sc.a sc.la sc.ra
        (fun _ => endClosedLb (Gg := hG.goose_globalGS) sc.cn true) $$ [] as %cerr ⟨%cres, #Hcl, -⟩
    · iframe Hca
      imod close_closed_au (Gg := hG.goose_globalGS) sc.cn true $$ Hcis with ⟨%st, %d, Hend, Hdir, Hk⟩
      imodintro
      iexists st, d
      iframe Hend Hdir
      iintro %cres %st' %d' %hco Hend Hdir
      imod Hk $$ %cres %st' %d' %hco Hend Hdir with ⟨-, Hc⟩
      imodintro
      iexact Hc
    (try wp_auto)
    ihave Hinv := Hre $$ %wr %(some k) Htok %hnone
    wp_apply wp_Unlock $$ [$Hwmu $Hlk Hinv]
    · inext
      iapply (and_elim_r (PROP := IProp GF)) $$ Hinv
      iexact Hcl
    (try wp_auto)
    ihave #Hes := _root_.Perennial.net.resErr_errStr _ _ _ _ _ _ _ $$ HE
    unfold _root_.Perennial.net.errStr
    icases Hes with ⟨%ii, %hii, #Hem⟩
    ihave #Hm := Hem $$ Hsys
    simp only [interface.mkOk] at hii
    cases hii
    ihave Harg := fmt.isArg_error _ opError_fmt.1 opError_fmt.2 $$ Hm
    wp_apply wp_slice_literal (V := GoInterface) [_]
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    (try wp_auto)
    wp_apply (wp_Sprintf go!"transport: %v"
        [.lit go!"transport: ", .dir none _root_.Perennial.fmt.verb_v] _ [_]
        [.method fun _ => True] _ (by fmt_encode) (by fmt_fits)) $$ [$Hsl] as %msg -
    · iapply BigSepL2.bigSepL2_cons.2
      isplitl
      · iexact Harg
      · iapply BigSepL2.bigSepL2_nil.2; itrivial
    (try wp_auto)
    iapply HΦ
    iframe Hb HQ
    ipureintro; exact .inr ⟨_, rfl⟩

end proof

end EtcdGrove
end Perennial
