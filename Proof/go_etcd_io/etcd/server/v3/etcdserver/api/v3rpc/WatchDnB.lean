/-
**The watch stream's content with the principal's binding a parameter** (#84 T1, #92 7728983590, 2026-12-15).
Lean-first.

`watchDnT` (`InvWatch.lean`) states a created response's authorization through `watchAuthedT`, whose principal
binding is `infoBoundT` at the tag's mode: with auth on, the token issued under the mode's auth names. A service
table at stable names would then need the serving generation's issued tokens mirrored at the stable names. The forms
here take the binding `B` of the checked principal as a parameter instead (`watchAuthedB`), and are otherwise
`watchAuthedT`, `ctrlWatcherT`, `ctrlOkT`, `watchDnT` word for word: the auth-on Watch entry
(`etcd_dist.etcdWatchDnVOn`) states the binding at the view (`infoBindV Γ.cl`), and `watchDnT_to_B` converts the
member's content, given the binding's conversion under an update.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvWatch

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section defsG
variable [GooseExts] [GooseInterp]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **`watchAuthedT` with the principal's binding `B`** (persistent for a persistent `B`): the watcher was
authorized, in the tag's mode, for a principal `info` that, in an auth-on mode, `B` binds. -/
def watchAuthedB (tag : GName) (B : go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF) (n : Nat)
    (key rangeEnd : GoString) : IProp GF :=
  iprop(∃ (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
    auth.modeTag tag M ∗ apply.watchClassFrom M n info key rangeEnd ∗
    □ (⌜M.isOn = true⌝ → B info))

/-- `ctrlWatcherT` with `watchAuthedB`. -/
def ctrlWatcherB (B : go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF) (r : WRun GF) (req : WatchReqM)
    (m : WatchRespM) : IProp GF :=
  match req with
  | .create c => if m.canceled then iprop(True) else
      iprop(∃ i : RegInfo, ⌜createRangeOk c m.watchId i.rg⌝ ∗ regIs r.γreg m.watchId i ∗
        idTok r.γtok m.watchId ∗ pkIs r.γpk m.watchId c.prevKv ∗ mvcc.api.wsSentLb r.ι i.k ∗
        (if c.startRev = W64 0 then ∃ Lr : mvcc.Log, r.W.histLb Lr ∗ ⌜i.lo = Lr.length⌝
         else iprop(⌜i.lo = sint.nat c.startRev⌝)) ∗
        watchAuthedB r.srv.tag B c.bound c.key c.rangeEnd)
  | _ => iprop(True)

/-- `ctrlOkT` with `ctrlWatcherB`. -/
def ctrlOkB (B : go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF) (r : WRun GF) (m : WatchRespM) :
    IProp GF :=
  iprop(∃ (i : Nat) (req : WatchReqM), upAtW r.γs i req ∗ ⌜ctrlAnswers req m⌝ ∗
    ctrlWatcherB B r req m ∗ ansTok r.γa i)

/-- `watchDnT` with `ctrlOkB`. -/
def watchDnB (B : go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF) (γs : StreamNames) (R : WSrv GF)
    (W : SrvW GF) (j : Nat) (m : WatchRespM) : IProp GF :=
  iprop(∃ r : WRun GF, ⌜r.srv = R ∧ r.W = W ∧ r.γs = γs⌝ ∗ streamAuxIs γs (auxOf r) ∗
    ⌜m.hdr.clusterId = R.cid ∧ m.hdr.memberId = R.mid⌝ ∗
    ((⌜m.src = none⌝ ∗ ctrlOkB B r m ∗ createdAfter r j m ∗ doneAt r j) ∨
      (⌜m.fragment = false⌝ ∗ mvccFragOk r j m)))

/-- **The member's authorization gives `watchAuthedB`**, given the binding's conversion under an update, at the tag's mode. -/
theorem watchAuthedT_to_B (tag : GName) (T : IProp GF) (tok : Option GoString)
    (B : go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF) [∀ info, Persistent (B info)]
    (n : Nat) (key rangeEnd : GoString) :
    (□ ∀ (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
        ⌜M.isOn = true⌝ -∗ auth.modeTag tag M -∗ infoBoundT T M tok info ={⊤}=∗ B info) ∗
      watchAuthedT tag T tok n key rangeEnd ⊢ |={⊤}=> watchAuthedB tag B n key rangeEnd := by
  unfold watchAuthedT watchAuthedB
  iintro ⟨#Hh, %M, %info, #Htag, Hcl, #Hb⟩
  by_cases hon : M.isOn = true
  · ihave Hi := Hb $$ %hon
    imod Hh $$ %M %info %hon Htag Hi with #HB
    imodintro
    iexists M, info
    iframe Htag Hcl
    iintro !> %_
    iexact HB
  · imodintro
    iexists M, info
    iframe Htag Hcl
    iintro !> %h
    exact absurd h hon

/-- **The member's response content gives `watchDnB`** (the server's TLS fact `tls`, the stream's token `tok`),
given the binding's conversion under an update at the server's TLS fact. -/
theorem watchDnT_to_B (tls : Loc → IProp GF) (γs : StreamNames) (R : WSrv GF) (W : SrvW GF)
    (tok : Option GoString) (B : go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF)
    [∀ info, Persistent (B info)] (j : Nat) (m : WatchRespM) :
    (□ ∀ (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
        ⌜M.isOn = true⌝ -∗ auth.modeTag R.tag M -∗ infoBoundT (tls R.s) M tok info ={⊤}=∗ B info) ∗
      watchDnT tls γs R W tok j m ⊢ |={⊤}=> watchDnB B γs R W j m := by
  unfold watchDnT watchDnB
  iintro ⟨#Hh, %r, %hr, Haux, %hh, Hout⟩
  obtain ⟨hrs, hrw, hrg⟩ := hr
  subst hrs hrw hrg
  icases Hout with (⟨%hsrc, Hc, Haf, Hdone⟩ | Hmv)
  · unfold ctrlOkT ctrlOkB
    icases Hc with ⟨%i, %req, Hup, %hans, Hw, Hat⟩
    ihave Hw' : iprop(|={⊤}=> ctrlWatcherB B r req m) $$ [Hw]
    · unfold ctrlWatcherT ctrlWatcherB
      cases req with
      | create c =>
        by_cases hc : m.canceled = true
        · simp only [hc, ↓reduceIte]
          imodintro; itrivial
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          icases Hw with ⟨%ri, %hrg', Hreg, Hid, Hpk, Hsent, Hlo, Ha⟩
          imod (watchAuthedT_to_B r.srv.tag (tls r.srv.s) tok B c.bound c.key c.rangeEnd) $$ [Ha] with Ha
          · iframe Hh Ha
          imodintro
          iexists ri
          iframe Hreg Hid Hpk Hsent Hlo Ha
          ipureintro; exact hrg'
      | cancel _ => imodintro; itrivial
      | progress => imodintro; itrivial
      | other => imodintro; itrivial
    imod Hw' with Hw'
    imodintro
    iexists r
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl⟩
    iframe Haux
    isplitr
    · ipureintro; exact hh
    ileft
    isplitr
    · ipureintro; exact hsrc
    iframe Haf Hdone
    iexists i, req
    iframe Hup Hw' Hat
    ipureintro; exact hans
  · imodintro
    iexists r
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl⟩
    iframe Haux
    isplitr
    · ipureintro; exact hh
    iright
    iexact Hmv

end defsG

end v3rpc
end EtcdGrove
end Perennial
