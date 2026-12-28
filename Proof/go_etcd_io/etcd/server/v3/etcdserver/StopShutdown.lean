/-
**`run`'s deferred shutdown: the apply thread's resources at the stop, `Cleanup` and the image**
(the restart plan's R2b-3d stage 5c/5d, 2026-11-05; `notes/restart-plan.md`, "R2b-3d stage 5").
Lean-first (no Rocq counterpart).

`run.spec`'s proof (`EtcdServer__run.lean`, `wp_proofG`, at a stop request) runs the deferred
shutdown: `close(stopping)` under `wgMu`, `cancel()`, `sched.Stop()` (the apply thread's resources
at the handed log `A` back, `applyResR`), `s.wg.Wait()`, `s.r.stop()` (`raftNode.stop.spec`),
`s.Cleanup()`, `close(done)` with the image escrowed. This file has the step that is about the
apply thread's resources rather than the control flow (what `raftNode.stop` takes out of them, the
WAL's apply half and the live transport for `Er.ST`, is `EtcdServer__run.lean`'s `stop_split`, the
rest kept as `applyResStopR`):
* `stop_cleanup_image`: `s.Cleanup()` from the rest, the stop's slot (`srvStop.slot`) and what
  `raftNode.stop` returned, giving the stopped member's image at auth off (`srvStopImage`): `Cleanup`'s
  precondition by gap 4's census (every store reader retired, the backend's whole open token) and
  the stop commit's request (`commitReq_freeze`), then the image from `Cleanup`'s post
  (`StopImage.stopImageG`, `stop_obs`, `stop_imageAt`, `RestConf.restModel_confState`, `srvFiles`;
  R6, 2026-11-07: over mvcc's API, the census by mvcc's reader tokens and `mvccClosed_rest.law`, the
  store's image by `mvccImage_stop.law`). Since R2d'a swap batch 4 (2026-11-07) in restart form, over `applyResStopR` and the ghost log
  (`stopCleanupImage.spec`; its first-start instance, the old text, was `specFirst`, deleted with
  the run swap, swap batch 5).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.CompactArm
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestConf
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthCompRows
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Cleanup
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.raftNode__stop
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopCensus
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyRDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CIPairLog
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopReadFacts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopAuthOff
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthSrv
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapOwnL

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The close of a stop channel at its internal names** (`wp_stop_chan_close` with the closer's
half of the flag and the channel's names given, not existential: the shutdown closes `s.stopping`
from `wgMu`'s resource, `stopPart`, and gives the lock back the flag discarded, at the same names). -/
theorem wp_stop_chan_close_at {ty : go.GoType} {dir : go.ChanDir}
    [ty ↓u go.ChannelType dir (go.StructType [])] (ch : GoChan) (γch : ChanNames)
    (γi : BroadcastInternalNames) (Q : IProp GF) :
    {{ isStopChanInternal ch γch γi Q ∗ dghostVar γi.doneGn (.own (1 : Qp).half) false ∗ □ Q }}
      (App (Val #(functions go.close [ty])) (Val #ch))
    {{ RET #(); dghostVar γi.doneGn .discard true }} := by
  iintro %Φ ⟨#Hint, Hown, #HQ⟩ HΦ
  ihave #Hint' := Hint
  unfold isStopChanInternal
  icases Hint' with ⟨#His_ch, #Hinv⟩
  iapply chan.wp_close (ct := ty) (V := Unit) ch γch $$ His_ch
  iintro _
  unfold closeAu
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  unfold stopChanInv
  icases Hi with ⟨%st, Hch, Hs⟩
  iexists st
  iframe Hch
  rcases st with (_ | ⟨_, _⟩) | _ | _ | _ | _ | _ | (_ | ⟨_, _⟩)
  all_goals dsimp only
  case Buffered.nil =>
    iintro Hch
    imod Hmask with -
    imod dghostVar_update_halves true _ _ _ $$ Hown Hs with ⟨Hown, -⟩
    imod dghostVar_persist _ _ _ $$ Hown with #Hown
    imod Hclose $$ [Hch] with -
    · inext; iexists .Closed []; dsimp only; iframe Hch
      isplitl []
      · imodintro; iexact HQ
      · iexact Hown
    imodintro
    iapply HΦ
    iexact Hown
  case Closed.nil =>
    icases Hs with ⟨-, #Hs⟩
    ihave %Hbad := dghostVar_agree _ _ _ _ _ $$ Hown Hs
    cases Hbad
  all_goals first | itrivial | (iexfalso; iexact Hs)

/-- **The apply thread's resources at the stop, in restart form, but what `raftNode.stop` takes**
(R2d'a A10 item 3; `stopCleanupImage.spec`'s since swap batch 4): `applyResR`'s without the WAL's apply half (`rnWalTokA`) and the membership resource
(`srvApRes`, whose live transport goes to `Er.ST`). -/
def applyResStopR (K : AuthC) (C : ApplyCtx GF) (k0 : Nat) (rp : RestartPt) (A : List EntryModel) : IProp GF :=
  iprop(∃ (B : ApplyBe GF) (st : ApplyState) (ai at' a t : w64) (cs : Loc) (x : apply.ApplyKV)
      (sa : auth.AuthState) (g : w64),
    ⌜beSucc C.γ C.E B.γ B.E⌝ ∗ isServerC K C.s B.γ C.ci B.TM B.E C.ρ C.γr ∗
    epAppliedIAddr C.ep ↦ ai ∗ epAppliedTAddr C.ep ↦ at' ∗ epConfState C.ep cs ∗
    epCsAt C.ρ.raft C.rn.k0 (ghostOf rp A) cs ∗
    srvSnapState C.s C.ep C.ms C.γs ai (W64 0) ∗ applyThread B.γ st ∗ applyBackend B.γ C.ci B.b ∗ ciApplying C.ci a t ∗
    srvLgReader C.s ∗ srvBemuReaderAt C.s C.E.γbe C.E.γlv ∗ srvWgReader C.s ∗ mvcc.api.mvccReaders B.E.γ 1 ∗
    srvApplyKVC K C.s B.E C.γw B.γ C.ρ.lw x sa ∗
    srvAppliedOwn C.γr g ∗ appliedLogAt C.γr g x.log ∗ kvRunM C.γr C.ai₀ C.c₀ (ghostOf rp A) x sa ∗
    srvRestRM B.E C.γr k0 rp A ∗ srvRLogLb C.ρ.raft rp.A₀ ∗
    (∃ kv : GoInterface, srvKVAddr C.s ↦□ kv ∗ □ mvcc.api.isMvcc kv B.E.γ ∗ ⌜kv = B.E.kv⌝) ∗
    (∃ w : Nat, srvWTTaken C.wt.cnt w) ∗ acTok C.γr.raft K (ciEff B.γ st.k) ∗
    -- (restart S6, CP2 route (C), 2026-11-13) at the ghost index `g` (until then Go's `ai`)
    srvSnapOwn C.s C.ci B.E C.γr B.γ g ∗
    ⌜loopOk B.γ st ai ∧ uint.Z ai = uint.Z C.ai₀ + A.length ∧ ciJ (ciEff B.γ st.k) C.c₀ g ∧
      uint.Z g ≤ uint.Z (ciEff B.γ st.k) ∧
      lastTermIs A at' ∧
      uint.Z g = uint.Z C.ai₀ + (ghostOf rp A).length ∧ rp.b ≤ A.length ∧
      (∀ m ∈ rp.A₀, m.typ = W32 0 ∨ m.typ = W32 1) ∧
      uint.Z C.ai₀ + rp.A₀.length ≤ uint.Z (ciEff B.γ st.k) ∧
      uint.Z C.ai₀ + rp.A₀.length + 1 < 2 ^ 64⌝)

/-- **`applyResStopR` at the start mode** (at `none` and the default families `applyResStopR`'s rows, with the
generation `tag` existential). (ledger "Amendment D1 stop path") At the server's families, as `applyResRL`: the
CI predicate `CIPc`, the hook predicate `HkS` and the batch lock's data family of the row's current generation
`TMt cl tag` (`isServerC`'s and the stop channels' `srvSnapOwnL`'s). -/
def applyResStopRL (lent : Option (SrvLent GF)) (K : AuthC) (C : ApplyCtx GF) (k0 : Nat) (rp : RestartPt) (A : List EntryModel)
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMt : Cluster → Option Nat → TMFam GF := fun cl _ => @metaTMR _ _ _ _ _ cl)
    -- (ledger "Amendment D1 run channel and row") `applyResRL`'s channel and backend row
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn)
    -- (ledger "Amendment D1 held family") the stop channels' held-lock family, by tag (default `TMt`'s)
    (TMht : Cluster → Option Nat → ApplyNames → TMFam GF := fun cl tag _ => TMt cl tag) : IProp GF :=
  iprop(∃ (B : ApplyBe GF) (tag : Option Nat) (st : ApplyState) (ai at' a t : w64) (cs : Loc) (x : apply.ApplyKV)
      (sa : auth.AuthState) (g : w64),
    ⌜beSucc C.γ C.E B.γ B.E⌝ ∗ isServerC K C.s B.γ C.ci B.TM B.E C.ρ C.γr (links C.γr k0 C.ρ.lw) (prs C.γr k0 B.γ.ph.ls)
      (CIPc C.γr.raft.raft.cl) HkS (TMt C.γr.raft.raft.cl tag)
      (SrvLent.tmhOpt lent (TMt C.γr.raft.raft.cl tag) (TMht C.γr.raft.raft.cl tag)) ∗
    epAppliedIAddr C.ep ↦ ai ∗ epAppliedTAddr C.ep ↦ at' ∗ epConfState C.ep cs ∗
    epCsAt C.ρ.raft C.rn.k0 (ghostOf rp A) cs ∗
    srvSnapState C.s C.ep C.ms C.γs ai (W64 0) ∗ applyThreadOpt B.γ qo st ∗ applyBackend B.γ C.ci B.b ∗ ciApplying C.ci a t ∗
    srvLgReader C.s ∗ srvBemuReaderAt C.s C.E.γbe C.E.γlv ∗ srvWgReader C.s ∗ mvcc.api.mvccReaders B.E.γ 1 ∗
    srvApplyKVC K C.s B.E C.γw B.γ C.ρ.lw x sa (be C.s B.E C.ρ.lw) (Chan B.γ C.ρ.lw) ∗
    srvAppliedOwn C.γr g ∗ appliedLogAt C.γr g x.log ∗ kvRunM C.γr C.ai₀ C.c₀ (ghostOf rp A) x sa ∗
    srvRestRM B.E C.γr k0 rp A ∗ srvRLogLb C.ρ.raft rp.A₀ ∗
    (∃ kv : GoInterface, srvKVAddr C.s ↦□ kv ∗ □ mvcc.api.isMvcc kv B.E.γ ∗ ⌜kv = B.E.kv⌝) ∗
    (∃ w : Nat, srvWTTaken C.wt.cnt w) ∗ acTok C.γr.raft K (ciEff B.γ st.k) ∗
    srvSnapOwnL lent C.s C.ci B.E C.γr B.γ g (TMt C.γr.raft.raft.cl tag) (TMht C.γr.raft.raft.cl tag) ∗
    ⌜loopOk B.γ st ai ∧ uint.Z ai = uint.Z C.ai₀ + A.length ∧ ciJ (ciEff B.γ st.k) C.c₀ g ∧
      uint.Z g ≤ uint.Z (ciEff B.γ st.k) ∧
      lastTermIs A at' ∧
      uint.Z g = uint.Z C.ai₀ + (ghostOf rp A).length ∧ rp.b ≤ A.length ∧
      (∀ m ∈ rp.A₀, m.typ = W32 0 ∨ m.typ = W32 1) ∧
      uint.Z C.ai₀ + rp.A₀.length ≤ uint.Z (ciEff B.γ st.k) ∧
      uint.Z C.ai₀ + rp.A₀.length + 1 < 2 ^ 64⌝)

/-- `kvRunM`'s log is committed (`r2d-prime`'s `kvRunM_lb`, `RunWindow.lean:212`). -/
theorem kvRunM_lbR (on : Bool) (γr : ReadNames) (ai₀ c₀ : w64) (A : List EntryModel)
    (x : apply.ApplyKV) (st : auth.AuthState) :
    kvRunM (GF := GF) γr ai₀ c₀ A x st ⊢ srvRLogLb γr.raft A ∗ kvRunM γr ai₀ c₀ A x st := by
  refine (persistent_entails_left ?_).trans sep_comm.1
  unfold kvRunM kvRunAtOn kvAppliedOn kvAppliedLOn
  iintro ⟨⟨⟨#H, -⟩, -⟩, -⟩; iexact H

/-- (k0, ledger 2026-12-12) `kvRunM`'s start: the KV names' `c0` Go's start `c₀` (`kvRunAtOn`'s). -/
theorem kvRunM_c0 (γr : ReadNames) (ai₀ c₀ : w64) (A : List EntryModel)
    (x : apply.ApplyKV) (st : auth.AuthState) :
    kvRunM (GF := GF) γr ai₀ c₀ A x st ⊢ ⌜γr.kv.c0 = c₀⌝ ∗ kvRunM γr ai₀ c₀ A x st := by
  refine (persistent_entails_left ?_).trans sep_comm.1
  unfold kvRunM kvRunAtOn
  iintro ⟨-, %h⟩; ipureintro; exact h.1

/-! ## The census (gap 4): every reader of the store retired, the backend's whole open token -/

/-- `a` and `b` copies of `P` are `a + b`. -/
theorem stop_rep_join (P : IProp GF) (a b : Nat) :
    ⊢ ([∗list] _x ∈ List.replicate a (), P) -∗ ([∗list] _x ∈ List.replicate b (), P) -∗
      [∗list] _x ∈ List.replicate (a + b) (), P := by
  iintro Ha Hb
  rw [← List.replicate_append_replicate]
  iapply BigSepL.bigSepL_append.2
  iframe Ha Hb

/-- `a` copies of `P` and one more are `a + 1`. -/
theorem stop_rep_cons1 (P : IProp GF) (a : Nat) :
    ⊢ ([∗list] _x ∈ List.replicate a (), P) -∗ P -∗ [∗list] _x ∈ List.replicate (a + 1) (), P := by
  iintro Ha H
  rw [List.replicate_succ]
  iapply BigSepL.bigSepL_cons.2
  iframe H Ha

/-- `a` copies of `P` are `b`, at `a = b`. -/
theorem stop_rep_cast (P : IProp GF) (a b : Nat) (h : a = b) :
    ([∗list] _x ∈ List.replicate a (), P) ⊢ [∗list] _x ∈ List.replicate b (), P := by
  subst h; exact .rfl

/-- **The storage-version monitor's read token's open share of the current backend `d`, at the stop**
(H2, `questions.md`; 2026-11-05): `srvWTPool`'s invariant holds the monitor's read token of the
backend its quarter of `E.γbe` names, or, while the monitor's session has it checked out, a part of
`E.γbe` with the monitor goroutine's receipt at the registered name (`W.reg`, `GoAttach`'s `γg.run`).
Once the shutdown's `Wait` returned (`goWaited γg`), no receipt is running (`goWaited_running`), so
the token is in. The stop takes its open share and leaves in its place an eighth of the apply
thread's quarter of `E.γbe` with its `goWaited` (so that no swap follows, and no second stop: three
halves of the receipts' authority with `GoAttach`'s invariant's). Stated at the apply thread's
quarter of `E.γbe` at `bkKey d` (which fixes the backend's names; an eighth comes back) and one
later credit (the invariant's opening). (R6, 2026-11-07, the `lean` merge: the pool's ghost
variable names the backend by its key `bkKey`, so the token's open share, the census's, rather than
the token at `d`'s parameters.) -/
theorem stop_monitorRT (E : apply.AEnv GF) (γp : WTNames) (γg : GoNames) (d : mvcc.KBReal) :
    £ 1 ∗ srvWTPool (GF := GF) E γp ∗ inv goAttachN (goAttachInv γg) ∗
      dghostVar γp.reg DFrac.discard (some γg.run) ∗ goWaited γg ∗
      dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d) ⊢
      |={⊤}=> dghostVar E.γbe (DFrac.own (1 : Qp).half.half.half) (bkKey d) ∗
        backend.bOpen d.γB backend.rdOpen := by
  iintro ⟨Hlc, #Hp, #Hgi, #Hreg, Hw, Hq⟩
  unfold srvWTPool
  iinv Hp with ⟨%a, %d0, >Ha, >Hg0, ⟨#Hs0, #Hbk⟩, >Hc, Hrt⟩ Hclose
  ihave %Hdd := dghostVar_agree E.γbe (bkKey d) _ (bkKey d0) _ $$ Hq Hg0
  have hγB : d0.γB = d.γB := (congrArg Prod.fst Hdd).symm
  imod lc_fupd_elim_later (E := ⊤ \ ↑srvWTN) $$ Hlc Hrt with Hrt
  icases Hrt with (⟨Hrt, Hmi⟩ | ⟨%q, Hdep, %r, #Hreg', Hrun⟩)
  · -- the token in: its open share out, an eighth of the quarter and `goWaited` in its place
    icases (dghostVar_split (GF := GF) E.γbe (bkKey d) (DFrac.own (1 : Qp).half.half.half)
      (DFrac.own (1 : Qp).half.half.half)) $$ [Hq] with ⟨Hq1, Hq2⟩
    · rw [DFrac.op_own, Qp.half_add_half]; iexact Hq
    iunfold apply.bkRT at Hrt
    icases Hrt with ⟨-, Ho⟩
    imod Hclose $$ [Ha Hg0 Hc Hq2 Hw Hmi] with -
    · inext
      iexists a, d0
      iframe Ha Hg0 Hs0 Hbk Hc
      iright
      iexists (1 : Qp).half.half.half
      rw [← Hdd]
      iframe Hq2
      iexists γg.run
      iframe Hreg
      iright
      iunfold goWaited at Hw
      iframe Hw Hmi
    imodintro
    iframe Hq1
    rw [← hγB]
    iexact Ho
  · -- checked out: the receipt is at `γg.run`
    ihave %Hr := dghostVar_agree γp.reg _ _ _ _ $$ Hreg Hreg'
    obtain rfl := Option.some.inj Hr
    icases Hrun with (⟨Hrun, -⟩ | ⟨Hw', -⟩)
    · iexfalso
      iapply goWaited_running γg
      iframe Hw
      iunfold goRunning
      iexact Hrun
    · -- a second stop's: three halves of the authority with the protocol's
      have hmask : (↑goAttachN : CoPset) ⊆ ⊤ \ ↑srvWTN :=
        sync.wg_mask_ndot_ne nroot "srvGoAttach" "srvWT" (by decide)
      imod inv_acc (E := ⊤ \ ↑srvWTN) (N := goAttachN) hmask $$ Hgi with ⟨Hi, -⟩
      iunfold goAttachInv at Hi
      icases Hi with ⟨%b, %ctr, %k, %pq, %pa, %dq, -, -, -, -, -, >Hra, -, -, -, >%Hdq, -⟩
      iunfold goWaited at Hw
      icombine Hw Hra gives %Hv0
      obtain ⟨Hv0, Hk⟩ := Hv0
      subst Hk
      have hf := (ownTokAuth_fractional (GF := GF) γg.run 0).fractional (1 : Qp).half (1 : Qp).half
      rw [Qp.half_add_half] at hf
      rcases Hdq with rfl | ⟨rfl, -, -, -, -⟩
      · exfalso
        rw [DFrac.op_own] at Hv0
        have h := DFrac.valid_own.1 Hv0
        have hq := ((1 : Qp).half).2
        simp only [Qp.val_add, Qp.val_one] at h
        grind
      · ihave H := hf.2 $$ [Hw Hra]
        · iframe Hw Hra
        icombine H Hw' gives %Hv
        obtain ⟨Hv, -⟩ := Hv
        exfalso
        rw [DFrac.op_own] at Hv
        exact Qp_one_add_not_le _ (DFrac.valid_own.1 Hv)

-- `stop_census` (the reader tokens, 2026-11-06) is `StopCensus.lean`'s.

/-! ## The image's configuration point -/

/-- **The stopped member's configuration point** (`srvDiskImage`'s): at the applied index `i` of
the server's log `A` (a first start: `pre = []`, `ai0 = 0`), past the bootstrap log, raft's
membership is the voters' simple one (`srv_confAt_simple`), and every conf state a restart can
build from the image's `members` bucket is it (`RestConf.restModel_confState`, its premises from
`srvRaftLogInv` and the committed log's conf changes, `srv_committed_ccBoot`), the
voters the bootstrap log's members, distinct (`srvRaftLogInv`'s; R2c-1, until then a premise). -/
theorem stop_imageConf (γ : ServerRaftNames) (γk : KVNames) (A : List EntryModel)
    (D : backend.Data) (i : w64) (hpre : γ.pre = []) (hi : uint.nat i = A.length)
    (hc0 : γk.c0 = W64 0)
    (hboot : γ.raft.boot.length ≤ A.length)
    (himg : imageRestAt γk γ.raft.boot i (γ.pre ++ A) D) :
    srvRaftLogInv (GF := GF) γ ∗ srvRLogLb γ A ⊢
      |={⊤}=> confAt γ.raft.cl (uint.nat i) (Membership.simple γ.raft.cfg) ∗
        ⌜∀ cs, v3ConfStateIs D cs → confStateIs cs (Membership.simple γ.raft.cfg)⌝ := by
  iintro ⟨#Hinv, #HA⟩
  ihave #Hinv' := Hinv
  iunfold srvRaftLogInv at Hinv'
  icases Hinv' with ⟨-, #Hcl, -, -, -, #Hb, %Hvs0⟩
  have hvs : _ ∧ _ := ⟨Hvs0.2.1, Hvs0.2.2.1⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨-, -, -, -, -, -, -, -, -, %Hurl, -, -, %Hbcc0⟩
  ihave %Hpfx := srvRLogLb_prefix γ _ A $$ [Hb HA]
  · iframe Hb HA
  ihave #HA' := HA
  iunfold srvRLogLb at HA'
  icases HA' with ⟨#Hl, %Hidx⟩
  have hlen : uint.nat i ≤ (srvLE γ A).length := by simp [srvLE, hpre, hi]
  imod srv_confAt_simple γ (srvLE γ A) (uint.nat i) hlen ⊤ (fun _ _ => CoPset.mem_full)
    (fun _ _ => CoPset.mem_full) $$ [Hinv Hl] with #Hc
  · iframe Hinv Hl
  imod srv_committed_ccBoot γ (srvLE γ A) ⊤ (fun _ _ => CoPset.mem_full) $$ [Hinv Hl] with %Hcc
  · iframe Hinv Hl
  imodintro
  iframe Hc
  ipureintro
  -- the log is the bootstrap log and the rest `R`
  obtain ⟨R, hR⟩ : (γ.raft.boot.map EntryModel.ofM) <+: A := by
    rcases Hpfx with h | h
    · exact h
    · have hl := h.length_le
      simp only [List.length_map] at hl
      have : A = γ.raft.boot.map EntryModel.ofM :=
        h.eq_of_length (by simp only [List.length_map]; omega)
      rw [this]; exact List.prefix_refl _
  -- a committed entry's conf change is `ccApplyOk`'s
  have hcfg : γ.raft.cfg = GMap.listToSet γ.raft.vs := rfl
  have hmem : ∀ m ∈ A, m.typ = W32 1 → ccWideOk γ.raft.cfg m.data := fun m hm ht =>
    Hcc m.toLE (by simp only [srvLE, hpre, List.nil_append]; exact List.mem_map_of_mem hm) ht
  have hbcc : ∀ e ∈ γ.raft.boot, ∀ cc, ccDecodeV1 e.Data' = some cc →
      ccAddOk (GMap.listToSet γ.raft.vs) cc :=
    -- (route B) the boot policy's, `srvClusterOk`'s boot fact
    fun e he cc hd => Hbcc0 e he cc hd
  have hcc : ∀ e ∈ R, e.typ ≠ W32 0 → ∀ cc, ccDecodeV1 e.data = some cc →
      ccApplyOk (GMap.listToSet γ.raft.vs) cc := by
    intro e he hne cc hd
    have hin : e ∈ A := by rw [← hR]; exact List.mem_append_right _ he
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hin
    obtain ⟨-, hty⟩ := Hidx k e (by rw [← hke]; exact List.getElem?_eq_getElem hk)
    rcases hty with h0 | ⟨h1, -⟩
    · exact absurd h0 hne
    · exact hmem e hin h1 cc hd
  -- the `members` bucket is the rest model's
  obtain ⟨f, -, hf⟩ := imageRestAt_rest himg
  have hD : D.lookup go!"members" =
      (restModel (W64 0) γ.raft.boot (γ.raft.boot.map EntryModel.ofM ++ R)).bk.lookup
        go!"members" := by
    rw [hf go!"members" (by simp [mvcc.restBuckets]) (by simp [auth.authBkts]), restLeasesWith_lookup_other _ _ _ _
      (by decide), hpre, List.nil_append, hR, hc0]
  have h := restModel_confState γ.raft.vs γ.raft.boot R hvs.2 hvs.1 Hurl hbcc hcc D hD
  exact h

/-- **`s.Cleanup()` at the stop, and the image** (see the file header; R2d'a swap batch 4,
2026-11-07: one spec in restart form, the old text its first-start instance, `specFirst`, until the
run swap, swap batch 5; until then also `StopR.lean`'s `stopCleanupImageR.spec`, inside the
replay window only): from the apply thread's resources at Go's handed log `A` in restart form at the
restart point `rp` (`applyResStopR`: the ghost rows at the ghost log `ghostOf rp A`, the backend's log
`rp.A₀` committed), the stop's slot but its raft part (with, #102 item 6, 2026-12-22, the
requests' readers, `srvReqRdStock`; until then the stop request's), the stop request's evidence and data directory
(`srvBootApplied`, `srvDataDir`: `srvStopReq`'s), and what `raftNode.stop` returned
(`raftNode.stop.spec`'s post; R6, 2026-11-07, the `lean` merge: the serving readers as mvcc's
reader tokens, until then 128 of mvcc's `storeReader`s) with the records' stored commit at least the ghost log (inside the
window `|A₀|`, from `raftNode.stop`'s post since S1, until then the restart data's `rnRestartOk_commit`), the member's image at the stopped
incarnation's names, of the ghost log (inside the window the backend's `A₀`: both committed and of
one length, so equal; past it Go's `A`). At a lent start (#102 item 6, 2026-12-22) it takes no raft state and no records
(`raftNode.stop` leaves them in the durability invariant, `RNEnv.keep`) and gives the escrow `IL`, not the image. Scope: `ai₀ = 0`,
`pre = []`; at any auth setting, the image at auth off only (`srvStopImage`; until 2026-12-24 auth off was a premise), at any compaction retention (M6b-1, 2026-12-10: `srvStop.census_readers` gives
the compactor's reader token at any retention, the compactor holding the store's `Rev` right instead;
until then no compactor, R2c-2: from the configuration's retention 0, the request's,
until then a premise; the `cmp` removal's Stage A, 2026-12-06: until then from no compaction mode, and
(2026-11-05) a store that does not compact, `E.cmp = false`). (R2c-1) The voters the bootstrap log's members,
distinct, are `srvRaftLogInv`'s. Besides: the write budget's invariant (the storage-version monitor's
read token, `stop_monitorRT`), `isServerApplyAll` (the KV names' start log), two later credits, and
(H2, 2026-11-05) the budget's register at `GoAttach`'s receipts' name and `Wait`'s `goWaited` (which
rule the monitor's open session out). A `Prop`, so that `run`'s proof takes it as a hypothesis. -/
abbrev stopCleanupImage.spec (lent : Option (SrvLent GF) := none) (IL : SrvLent GF → ReadNames → RNNames GF → GoString → IProp GF := srvImgNone)
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    -- (ledger "Amendment D1 stop path") the server's families, as `run.spec`'s; the start's server view at its
    -- generation `tag0` (the last ∀)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMt : Cluster → Option Nat → TMFam GF := fun cl _ => @metaTMR _ _ _ _ _ cl)
    -- (ledger "Amendment D1 run channel and row") the applier's channel and backend row (`applyResStopRL`'s)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn)
    -- (ledger "Amendment D1 held family") the stop channels' held-lock family, by tag (default `TMt`'s)
    (TMht : Cluster → Option Nat → ApplyNames → TMFam GF := fun cl tag _ => TMt cl tag) : Prop :=
  ∀ (K : AuthC) (C : ApplyCtx GF) (k0 : Nat) (rp : RestartPt) (A : List EntryModel) (Er : RNEnv GF)
    (γg : GoNames) (γcx : context.ContextNames) (v : RunFields) (SP : IProp GF)
    (TM : MetaCI → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (dd : GoString) (tag0 : Option Nat),
    C.E.authMode = K.mode →
    (Er.C = srvCM C.ρ C.E C.ai₀ C.c₀ C.x₀ ∧ Er.γr = C.γr ∧
      (uint.Z C.c₀ ≤ uint.Z C.ai₀ ∧ C.rn.pre = [] ∧ C.ai₀ = W64 0)) →
    storage.diskOk →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerC K C.s C.γ C.ci TM C.E C.ρ C.γr (links C.γr k0 C.ρ.lw) (prs C.γr k0 C.γ.ph.ls)
          (CIPc C.γr.raft.raft.cl) HkS (TMt C.γr.raft.raft.cl tag0)
          (SrvLent.tmhOpt lent (TMt C.γr.raft.raft.cl tag0) (TMht C.γr.raft.raft.cl tag0)) ∗
        isRaftNode Er C.rn (srvRAddr C.s) ∗
        -- (restart S6a) the member id is the raft node's (`isServerRunC`'s `Hmid`): the image's
        -- snapshot directory is at raft's names for it
        srvMemberIDAddr C.s ↦□ C.rn.id ∗
        srvRunFieldsAt C.s C.γr γg γcx v SP ∗
        applyResStopRL lent K C k0 rp A links prs qo CIPc HkS TMt Chan be TMht ∗
        -- (P10, 2026-12-11) the stop's slot past `raftNode.stop`'s claim, at the mode (`srvStop.restL_none`: at the
        -- plain mode the cleanup, census and image parts)
        srvStop.restL lent C.s cfg C.E C.rn ∗
        srvDataDir C.s dd ∗
        srvBootApplied C.ρ ∗
        (∃ x, nodeVacantA C.rn.node.cl C.rn.id x) ∗
        -- (#102 item 6, 2026-12-22) at a lent start nothing of raft's state or records: `raftNode.stop` left them in the
        -- durability invariant (`RNEnv.keep`)
        -- (2026-12-28) the shares of the snapshot directory of the apply thread and the transport, back from the stop
        (bif lent.isSome then emp else iprop((rnSnapShrOf C.rn.node C.rn.id ∗ rnSnapShrOf C.rn.node C.rn.id) ∗
          ∃ (S : RaftState) (σ : StorContents), raftState C.rn.node.cl C.rn.id S ∗
          rnWalClosed C.rn (srvRAddr C.s) σ ∗
          ⌜StorageHoldsHF S σ ∧ (C.rn.pre ++ ghostOf rp A).length ≤ σ.commit⌝ ∗
          -- (R3-37, 2026-11-29) the records' base within the handed log, or its `.snap.db` saved
          walBaseIn (C.rn.node.snapLoc C.rn.id) σ (C.rn.pre ++ A).length ∗
          -- (R2d, Q14 (a), DRAFT) the records' snapshot certificate (`raftNode.stop`'s)
          walSnapCert C.rn.node.cl σ ∗
          -- (restart S6) the committed log the durable state agrees with (`raftNode.stop`'s)
          (∃ l', isCommittedLogLb C.rn.node.cl l' ∗ ⌜σ.b ≤ l'.length ∧ DurAgrees S l'⌝))) ∗
        srvWTPool C.E C.wt ∗ isServerApplyAll C.s C.γr ∗ £ 2 ∗
        -- (H2, 2026-11-05) the budget's register at `GoAttach`'s receipts, and `Wait` returned
        dghostVar C.wt.reg DFrac.discard (some γg.run) ∗ goWaited γg }}
      (App (Val (C.s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Cleanup")) (Val #()))
    {{ RET #(); srvStopImgL IL lent C.ρ C.rn dd }}

/-- `kvRunM`'s auth state is the committed log's, of revision at least 1 (`srvAuthAtLog_rev_pos`). -/
theorem kvRunM_rev (γr : ReadNames) (ai₀ c₀ : w64) (A : List EntryModel) (x : apply.ApplyKV)
    (st : auth.AuthState) :
    kvRunM (GF := GF) γr ai₀ c₀ A x st ⊢ ⌜1 ≤ st.revision⌝ ∗ kvRunM γr ai₀ c₀ A x st := by
  refine (persistent_entails_left ?_).trans sep_comm.1
  unfold kvRunM kvRunAtOn kvAppliedOn kvAppliedLOn
  iintro ⟨⟨⟨-, -, -, %Hl⟩, -⟩, -⟩
  ipureintro
  have hsa : st = kvAuth γr.kv A := by unfold kvAuth; rw [← Hl]
  rw [hsa]; exact srvAuthAtLog_rev_pos γr.kv A

/-- **The stopped backend's auth buckets** (no-mode N3 m5a, the stop at `.on γa`): an observation
`RL` of `d`'s auth buckets at `st` (`stop_authOpen`'s, kept past the backend's `Close`), with the
stopped lock's half of the tracked buckets (`bStopView`'s `rbOwn`), says the image `D` holds `st`
(`authBucketsAt` reads only the auth buckets, tracked rest buckets). -/
theorem stop_authObs (d : mvcc.KBReal) (W Pk RL : IProp GF) (D : backend.Data) (st : auth.AuthState) :
    backend.bStopView d.γB d.P W Pk D ∗ RL ∗
      □ (∀ r : GMap GoString backend.BktData, RL -∗ backend.rbOwn d.γB r -∗
          ⌜authBucketsAt st r⌝ ∗ RL ∗ backend.rbOwn d.γB r) ⊢
    backend.bStopView d.γB d.P W Pk D ∗ ⌜authBucketsAt st D⌝ := by
  iintro ⟨Hsv, HRL, #Hlaw⟩
  iunfold backend.bStopView at Hsv
  icases Hsv with ⟨HW, HPk, HX, Hhk, Hrb, Hfkd, Hfk⟩
  icases Hlaw $$ %(backend.rbData d.P D) HRL Hrb with ⟨%hab, -, Hrb⟩
  isplitl [HW HPk HX Hhk Hrb Hfkd Hfk]
  · iunfold backend.bStopView; iframe HW HPk Hhk Hrb Hfkd; iframe HX Hfk
  ipureintro
  exact authBucketsAt_congr st D (backend.rbData d.P D)
    (fun n hn => (rbData_real_lookup d D n (authBkts_rest n hn)).symm) hab

/-- (ledger "Amendment D1 run row at stop") **The default row's view at the stop**: `srvBeOwn` is the ordinary
entries' part `srvBeOwnLent`, the share invariant and the row's quarter `srvShareQ` (`SnapshotRow.physical`'s view,
its `carry`, the other lend quarter, dropped: the stop keeps no lend). -/
theorem srvBeOwn_stopView (s : Loc) (E : apply.AEnv GF) (lw : GName) :
    srvBeOwn (GF := GF) s E lw ⊢ srvBeOwnLent s E lw ∗ ∃ d : mvcc.KBReal,
      ⌜E.BkTie = srvBkTie d⌝ ∗ inv shareN (srvShare E.γ d E.γl) ∗ srvShareQ E.γ d := by
  iintro H
  icases srvBeOwn_share s E $$ H with ⟨Hbo, Hown⟩
  icases (srvBeOwnLentFull_split s E lw).1 $$ Hbo with ⟨Hbo, -⟩
  iframe Hbo Hown

/-- (ledger "Amendment D1 run row at stop") **The stop's image at the default row**: `mvccImage_stop.law` at the
window share and the row's quarter `srvShareQ`, joined for the call and split again after (`SnapshotRow.physical`'s
`image`, at the stop). -/
theorem srvStopWith_physical (hj : mvcc.api.mvccBackend_join.law (GF := GF))
    (Hp : mvcc.api.persistent.law (GF := GF)) (hStop : mvcc.api.mvccImage_stop.law (GF := GF))
    (kv : GoInterface) (γ : mvcc.api.MvccName) (d : mvcc.KBReal) (P : IProp GF) :
    srvApi.stopWith kv γ d P iprop(srvShareQ γ d ∗
      mvcc.api.mvccBackend γ srvWindowShare (mvcc.api.etcdStorage d) P) := by
  intro D Φ
  iintro ⟨Hmv, ⟨Hq, HB⟩, Hsv, HAU⟩
  iunfold srvShareQ at Hq
  icases Hq with ⟨%P', Hq⟩
  imod hj γ srvWindowShare (1 : Qp).half.half (mvcc.api.etcdStorage d) P P' $$ [HB Hq] with HB
  · iframe HB; inext; iexact Hq
  isimp only [srvWindowShare_add] at HB
  imod hStop kv γ d P D Φ $$ [Hmv HB Hsv HAU] with ⟨HB, Hsv, Himg⟩
  · iframe Hmv HB Hsv HAU
  ihave HB : mvcc.api.mvccBackend γ (srvWindowShare + (1 : Qp).half.half) (mvcc.api.etcdStorage d) P $$ [HB]
  · rw [srvWindowShare_add]; iexact HB
  icases ((Hp.2.2.2.2.2.2.2.2.2 γ (mvcc.api.etcdStorage d) P).fractional
    srvWindowShare (1 : Qp).half.half).1 $$ HB with ⟨HB, Hq⟩
  imodintro
  iframe Hsv Himg HB
  iunfold srvShareQ; iexists P; iexact Hq

/-- `stopCleanupImage.spec`'s proof, from `Cleanup`'s spec, the stop commit's request's callees
(`commitReq_freeze`'s) and mvcc's laws (R6, 2026-11-07: the reader tokens' split, the closed store's
rest, the stopped backend's image, persistence and reachability); one tail over the ghost log `G` (R2d'a swap batch 4: until then
the frozen proof at Go's log and `StopR.lean`'s `stop_cleanup_imageR` inside the window). -/
theorem stop_cleanup_image (hCl : EtcdServer.Cleanup.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hRS : mvcc.api.mvccReaders_split.law (GF := GF))
    (hCR : mvcc.api.mvccClosed_rest.law (GF := GF))
    (hStop : mvcc.api.mvccImage_stop.law (GF := GF))
    (hj : mvcc.api.mvccBackend_join.law (GF := GF))
    (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvcc.api.mvccState_reachable.law (GF := GF))
    -- (keepfix (c) step 1, sub-goal 1; pending until the bootlaw merge) the hooks' `srvTermPos`
    (hTP : srvTermPos_of_cluster.law (GF := GF))
    -- (no-mode N3 m5a, 2026-12-06) the auth store's `Close` (every server's auth applier is on)
    [authSem : go_etcd_io.etcd.server.v3.auth.Assumptions]
    (hAC : auth.authStore.Close.spec (GF := GF) (hG := hG))
    (qo : Option Qp := none)
    -- (ledger "Amendment D1 stop path") the server's families, and the laws the stop reads them through: the stop
    -- commit's request at the generation's lock and the CI predicate (`tmFreezeLaw`, at the trivial `Pr`/`Hk` of
    -- `srvStopChans`), and the stopped lock's observation (`tmStopObsLaw`)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMt : Cluster → Option Nat → TMFam GF := fun cl _ => @metaTMR _ _ _ _ _ cl)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)]
    (hFz : ∀ cl tag, tmFreezeLawH (GF := GF) (hG := hG) cl (TMt cl tag) (CIPc cl) := by
      exact fun cl _ => tmFreezeLawH_of (tmFreezeLaw_default cl _ (fun _ _ _ _ _ => by iintro H; iexact H)))
    (hOb : ∀ cl tag, tmStopObsLaw (GF := GF) cl (TMt cl tag) := by exact fun cl _ => tmStopObsLaw_default cl)
    -- (ledger "Amendment D1 run channel and row") the applier's channel and backend row (`applyResStopRL`'s)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn)
    -- (ledger "Amendment D1 run row at stop") the row's quarter, its view at the stop (the `carry` dropped) and the
    -- stop's image at the row's quarter and the window share; defaults the physical row's
    (rowOwn : mvcc.api.MvccName → mvcc.KBReal → IProp GF := srvShareQ)
    (hRowV : ∀ s E lw, be s E lw ⊢ srvBeOwnLent (GF := GF) s E lw ∗ ∃ d : mvcc.KBReal,
      ⌜E.BkTie = srvBkTie d⌝ ∗ inv shareN (srvShare E.γ d E.γl) ∗ rowOwn E.γ d := by
      exact fun s E lw => srvBeOwn_stopView s E lw)
    (hRowS : ∀ kv γ d P, srvApi.stopWith (GF := GF) kv γ d P iprop(rowOwn γ d ∗
      mvcc.api.mvccBackend γ srvWindowShare (mvcc.api.etcdStorage d) P) := by
      exact fun kv γ d P => srvStopWith_physical hj Hp hStop kv γ d P) :
    stopCleanupImage.spec (GF := GF) (hG := hG) none srvImgNone
      (fun γr _ lw => srvLink γr.raft.raft lw) (fun _ _ _ _ => iprop(True)) qo CIPc HkS TMt Chan be := by
  intro K C k0 rp A Er γg γcx v SP TM cfg dd tag0 hM hEr hdisk
  rw [srvStop.restL_none, srvStopImgL_none]
  simp only [Option.isSome_none, cond_false]
  iintro %Φ ⟨#Hpkg, #Hsrv0, #Hrn, #Hmidr, #Hrf, Hres, ⟨Hclp, Hcsp, Himp⟩, #Hdd, #Hba, Hvac,
    ⟨⟨Hsh1, Hsh2⟩, %S, %σ, Hrst, Hwc, %hσ, #Hbi, #Hσc, #Hdag⟩, #Hpool, #Hsa, Hlc, #Hreg, Hwd⟩ HΦ
  -- (no-mode N3 m5a) every server's auth applier is on (`isServerC`'s), so the component is `on`
  ihave %hon : ⌜C.E.authMode.isOn = true⌝ $$ [Hsrv0]
  · iunfold isServerC at Hsrv0
    icases Hsrv0 with ⟨-, -, -, -, -, -, -, -, %h, -⟩
    ipureintro; exact h
  cases K with
  | off =>
    exfalso
    simp [hM, AuthC.mode, auth.AuthMode.isOn] at hon
  | on γa => ?_
  have hM' : C.E.authMode = .on γa := hM
  unfold applyResStopRL
  simp only [srvSnapOwnL.eq_1, srvSnapResL.eq_1]
  icases Hres with ⟨%B, %tag, %st, %ai0g, %at', %a, %t, %cs, %x, %sa, %ai, %hB, #Hsrv, -, -, -, -, -, Hst,
    Hab, -, -, Hbr, -, Hrdk, HKV, Hao, #Hlog, Hkr, HRs, #HlbA0, #Hkv, -, -, Hso, %hp⟩
  obtain ⟨hc0a, hpre, hai0⟩ := hEr.2.2
  have hc00 : C.c₀ = W64 0 := by rw [hai0] at hc0a; word
  -- the current backend's environment is the start's on another backend
  obtain ⟨-, pB, PB, fB, cB, ROB, RWB, γlB, γkB, γoB, PrBB, hEB⟩ := hB
  have hBbe : B.E.γbe = C.E.γbe := by rw [hEB]; rfl
  have hBlv : B.E.γlv = C.E.γlv := by rw [hEB]; rfl
  have hBam : B.E.authMode = .on γa := by rw [hEB]; exact hM'
  have hBγ : B.E.γ = C.E.γ := by rw [hEB]; rfl
  -- the apply thread's view of the server: its backend `d`, with its hooks
  ihave #HsrvI := (isServerM_C (AuthC.on γa) C.s B.γ C.ci B.TM B.E C.ρ C.γr (CIP := CIPc C.γr.raft.raft.cl)
    (HkS := HkS) (TMs := TMt C.γr.raft.raft.cl tag) (TMh := _)).2 $$ Hsrv
  ihave #Hsrv' := Hsrv
  iunfold isServerC at Hsrv'
  icases Hsrv' with ⟨%hρ, #HCI, -, ⟨%vf, #Hf⟩, -⟩
  -- (2026-12-28) the return's step takes a crash token (`srvSnapSlot_join`)
  iapply wp_ncfupd_post _ _ rfl
  -- (R2d'a swap batch 4) the ghost log `G` (`ghostOf rp A`, the ghost index `ai` at it): inside the
  -- window the backend's `A₀` (both committed, of one length), past it Go's; the rest buckets at an
  -- image `rG` with the model's buckets either way (inside, the replay's, `restReplay_bk`)
  ihave ⟨#HlbG, Hkr⟩ := kvRunM_lbR true C.γr C.ai₀ C.c₀ (ghostOf rp A) x sa $$ Hkr
  ihave ⟨%hrev, Hkr⟩ := kvRunM_rev C.γr C.ai₀ C.c₀ (ghostOf rp A) x sa $$ Hkr
  -- the store invariant, the raft log's, the KV's and the auth store's tie (`srvKVInvs`')
  ihave #HsrvI' := HsrvI
  iunfold isServerM at HsrvI'
  icases HsrvI' with ⟨-, -, -, -, Hat, -, -⟩
  iunfold srvAtomicsM at Hat
  icases Hat with ⟨-, -, Hki⟩
  ihave #Hkis := srvKVInvsM_true C.s B.E C.γr $$ Hki
  iunfold srvKVInvs at Hkis
  icases Hkis with ⟨#Hkvi, -, #Hrl, #Htie, #Hks, %Hwit, %hNx, -⟩
  -- (k0) the rest buckets the model's whatever the start index (`restModelAt_bk_inv`: `c0 = 0`)
  ihave ⟨%hkc0, Hkr⟩ := kvRunM_c0 C.γr C.ai₀ C.c₀ (ghostOf rp A) x sa $$ Hkr
  ihave %hbkA0 := restModelAt_bk_inv C.γr k0 rp.A₀ (by rw [hkc0, hc00]; simp) $$ [Hrl HlbA0]
  · first | iframe Hrl HlbA0 | (rw [← hρ]; iframe Hrl HlbA0)
  ihave %hbkG := restModelAt_bk_inv C.γr k0 (ghostOf rp A) (by rw [hkc0, hc00]; simp) $$ [Hrl HlbG]
  · first | iframe Hrl HlbG | (rw [← hρ]; iframe Hrl HlbG)
  ihave %hpc := srvRLogLb_prefix C.γr.raft (ghostOf rp A) rp.A₀ $$ [HlbG HlbA0]
  · rw [← hρ]; iframe HlbG HlbA0
  obtain ⟨rG, hRG, hbk⟩ : ∃ rG : apply.RestM, srvRestRM B.E C.γr k0 rp A =
      srvRestRpM B.E C.γr (ghostOf rp A) rG ∧
      rG.bk = (restModel C.γr.kv.c0 C.γr.raft.raft.boot (C.γr.raft.pre ++ ghostOf rp A)).bk := by
    by_cases hwin : A.length < rp.A₀.length
    · have hl : (ghostOf rp A).length = rp.A₀.length := by
        simp only [ghostOf, List.length_append, List.length_drop]; omega
      have hGA : ghostOf rp A = rp.A₀ := by
        rcases hpc with h | h
        · exact h.eq_of_length hl
        · exact (h.eq_of_length hl.symm).symm
      refine ⟨restReplay C.γr k0 rp A, ?_, ?_⟩
      · rw [srvRestRM_in B.E C.γr rp A hwin, hGA]
      · rw [hGA]; exact (restReplay_bk C.γr rp A).trans hbkA0
    · have hp' : rp.A₀.length ≤ A.length := by omega
      refine ⟨restModelAt C.γr.kv.c0 C.γr.raft.raft.boot k0 (C.γr.raft.pre ++ ghostOf rp A), ?_, ?_⟩
      · rw [srvRestRM_past B.E C.γr rp A hp', ghostOf_past rp A hp', srvRestRpM_model]
      · exact hbkG
  have hAG : A.length ≤ (ghostOf rp A).length := by
    simp only [ghostOf, List.length_append]; omega
  rw [hRG]
  generalize ghostOf rp A = G at hp hbk hAG hσ ⊢
  iunfold srvFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, -, %Henv, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hbh, -⟩
  iunfold srvBeHooked at Hbh
  icases Hbh with ⟨%d, %bh, %lgh, %gx, %Hd, -, #Hbhk, #HhkAt, -⟩
  obtain ⟨hBT, hcK, hhP, hPk, hbo, hbc, hγck, -⟩ := Hd
  obtain ⟨-, -, -, γB, HH, hRO, -, d', _al, _stl, _lp, hBT', hγB, -⟩ := Henv
  have hdd' : d' = d := srvBkTie_inj d' d (hBT'.symm.trans hBT)
  subst d' γB
  haveI : ∀ l, Persistent (B.E.Nx l) := by rw [hNx]; intro l; unfold kvNxOn; infer_instance
  haveI : ∀ l, Timeless (B.E.Nx l) := by rw [hNx]; intro l; unfold kvNxOn; infer_instance
  haveI : ∀ c, Persistent (B.E.Cp c) := by rw [Hwit.2]; intro c; infer_instance
  haveI : ∀ c, Timeless (B.E.Cp c) := by rw [Hwit.2]; intro c; infer_instance
  -- (keepfix (c)) a committed entry's term is not 0 (the stop commit's hook keeps `metaTMR`)
  ihave #Htp := srvRaftLogInv_termPos hTP _ $$ Hrl
  -- the lessor's stop right and the auth store's invariant at the server's field (the slot's)
  icases srvStop.cleanup_pieces C.s C.E $$ Hclp with ⟨Hrds, ⟨%lp, #Hlpa, Hlst⟩, #Hcon⟩
  iunfold srvCleanupOn at Hcon
  ihave Hcon' := Hcon $$ %γa %hM'
  icases Hcon' with ⟨%stl, %R, #Hstla, #HaInv⟩
  -- the snapshot path's resources at the current backend: its stop channels at the store's write
  -- invariant, the constructors' half of the open token, the backend's file and its directory entry
  icases Hso with ⟨%γm, %cm, #Hsro, %hcm, Hγm, Hsr⟩
  -- (restart S6a) the member's snapshot directory, at raft's names for the member
  iunfold srvSnapRO at Hsro
  icases Hsro with ⟨%cfgs, %sso, %-, %-, %-, %γdo, %idm, %-, %-, %-, %-, %-, %-, %-, %Hsrop,
    -, -, #Hddo, -, -, -, -, -, -, -, -, -, -, #Hmidm, #Hsdinv, -⟩
  icombine Hmidr Hmidm gives %hidm
  have hloc : C.γr.raft.raft.snapLoc C.rn.id = some γdo := by
    rw [hidm]; exact Hsrop.2.2.2.1
  iunfold srvSnapRes at Hsr
  icases Hsr with ⟨%d2, %al2, %dd2, %hd2, #Hsch, Hhalf, -, #Hdd2, Hpath, -, #Hbf⟩
  have hd2' : d2 = d := srvBkTie_inj d2 d (hd2.symm.trans hBT)
  subst d2
  -- the apply thread's KV resources, with its auth row (`srvAuthApplyResB`)
  ihave HKV := (srvApplyKVM_C (AuthC.on γa) C.s B.E C.γw x sa (be C.s B.E C.ρ.lw) (Chan B.γ C.ρ.lw)).2 $$ HKV
  iunfold srvApplyKVM at HKV
  iunfold srvApplyKVOn at HKV
  icases HKV with ⟨%ua, -, -, -, Hakv, Hbo, -, HAR, -, -⟩
  icases srvApplyKVW_open B.E ua x $$ Hakv with ⟨%p, %c, -, -, Hws, Hkb, Hcmo, -⟩
  iunfold apply.kvBk at Hkb
  icases Hkb with ⟨%B2, HmB, Htk, -, HtB⟩
  ihave %HB2 : ⌜B2 = d⌝ $$ [HtB]
  · rw [hBT]; iunfold srvBkTie at HtB; iexact HtB
  subst B2
  iunfold apply.cmpOwn at Hcmo
  icases Hcmo with ⟨Hop, Hcr⟩
  icases apply.cmpRight_agree (Chan B.γ C.ρ.lw).loan B.E x.log c x.crev
    $$ [$Hws $Hcr] with ⟨%hcx, Hws, Hcr⟩
  subst hcx
  icases hRowV C.s B.E C.ρ.lw $$ Hbo with ⟨Hbo, %d5, %hd5, -, Hown⟩
  have hd5' : d5 = d := srvBkTie_inj d5 d (hd5.symm.trans hBT)
  subst d5
  iunfold srvBeOwnLent at Hbo
  icases Hbo with ⟨%d3, %hd3, Hbe, Hg, #HbRO, HbPl, Hrt, Hlv, #Hsh, -, -⟩
  have hd3' : d3 = d := srvBkTie_inj d3 d (hd3.symm.trans hBT)
  subst d3
  -- (B3, d6 §13.12.1) the stop takes the whole share: the share invariant's half, lent for good
  -- (ledger "Amendment D1 run row at stop") the window share: the row's quarter stays the row's
  imod srvShare_lendThree hj B.E.γ d B.E.γl (B.E.Pk d) $$ Hsh HmB Htk with HmB
  -- (2026-11-29, the meta-read fix) with the apply thread's meta reader's share (`applyMeta`)
  iunfold applyBackend at Hab
  icases Hab with ⟨-, Hmo⟩
  ihave HoMeta := applyMeta_share B.γ B.b d.γB hbo hbc $$ Hmo
  iunfold apply.bkRT at Hrt
  icases Hrt with ⟨-, HoA⟩
  rw [hBbe, hBlv]
  -- the monitor's read token's open share (H2)
  icases (lc_split (n := 1) (m := 1)).1 $$ Hlc with ⟨Hlc1, Hlc2⟩
  ihave #Hrf' := Hrf
  iunfold srvRunFieldsAt at Hrf'
  icases Hrf' with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hgok, -⟩
  iunfold srvGoAttachOk at Hgok
  icases Hgok with ⟨%gch, %gc, -, -, -, #Hginv, -⟩
  imod stop_monitorRT C.E C.wt γg d $$ [Hlc1 Hg Hwd] with ⟨Hg, HoM⟩
  · iframe Hlc1 Hpool Hginv Hreg Hwd Hg
  -- (no-mode N3 m5a, design (c)) the auth store closed off (`stop_authOpen`: the deployment's auth
  -- setting `false`): the realization's share of the open token back, with an observation of the auth
  -- buckets that outlives the backend's `Close`; the token provider's admin share for the store's `Close`
  iunfold srvAuthApplyResB at HAR
  icases HAR with ⟨%stl', %d4, %Pk4, %hd4, #Hsf, Har, -, -⟩
  have hd4' : d4 = d := srvBkTie_inj d4 d (hd4.1.symm.trans hBT)
  subst d4
  ihave Har : authApplyResB (GF := GF) (.on γa) stl' sa d Pk4 B.E.f B.E.RD B.E.adminGate $$ [Har]
  · rw [← hBam]; iexact Har
  simp only [authApplyResB]
  icases Har with ⟨%hs, %P0, %f0, %T, %be0, Hfu, -, -, Hwh, -, Hpub, Htpa, %Hl, -, -, #Hins, -⟩
  iunfold auth.authOwnFu at Hfu
  icases Hfu with ⟨Hown, -⟩
  imod stop_authRetire γa hs sa stl' T d B.E.RD Hl hrev B.E.adminGate $$ [Hown Hwh Hpub]
    with ⟨Hcin, Hretd, %RL, HRL, #Hlaw⟩
  · iframe Hown Hwh Hpub Hins
  ihave #Hacl := authCloser_of_inv hAC stl R (.on γa) T $$ HaInv
  icombine Hstla Hsf gives %Hstl
  obtain rfl : stl = stl' := by
    have h := Hstl
    simp only [auth.authIface, interface.mkOk, GoInterface.ok.injEq] at h
    injection h with _ h2
    exact GoGlobalContext.intoVal_inj_loc h2
  -- the census (gap 4): the slot's reader tokens with the compactor's, the caller's, the apply
  -- thread's, every one of the store's
  iunfold srvRunFieldsAt at Hrf
  icases Hrf with ⟨-, -, -, -, -, -, -, #Hcpa, #Hcpok, -⟩
  ihave Hcr0 := srvStop.census_readers C.s C.E cfg $$ Hcsp
  rw [hBγ] at *
  ihave Hlv : dghostVar C.E.γlv (DFrac.own (1 : Qp).half) false $$ [Hlv]
  · rw [← hBlv]; iexact Hlv
  -- (#102 item 6, 2026-12-27) with the requests', which `run` collected after `s.wg.Wait()`
  ihave Hrs := srvReqRdStock_whole hRS C.E.γ C.E.γlv $$ [Hcr0 Hrdk Hrds Hlv]
  · iframe Hcr0 Hrdk Hrds Hlv
  icases Hrs with ⟨Hrs, Hlv⟩
  -- (2026-12-05, `/version`'s item 1) with `bemu`'s pool share, which `Cleanup` takes under the lock
  -- (#102 item 6) the auth store's `Close` gives the backend's whole currency, with which the auth readers' share of the
  -- open token comes home (`stop_authRelease`)
  ihave Hwand : iprop((auth.tpAdmin stl (.on γa) ∗ auth.authShutM (.on γa) ∗ auth.closeOut (.on γa) T) ∗ dghostVar C.E.γlv DFrac.discard true ∗ mvcc.api.mvccClosed C.E.γ ∗ mvcc.api.mvccReaders C.E.γ mvcc.api.mvccReaderN ∗
        mvcc.api.mvccBackend C.E.γ srvWindowShare (mvcc.api.etcdStorage d) (B.E.Pk d) ∗ backend.bOpen d.γB backend.rdOpen ={⊤}=∗
      backend.bOpen d.γB 1 ∗ mvcc.api.mvccBackend C.E.γ srvWindowShare (mvcc.api.etcdStorage d) (B.E.Pk d) ∗ True)
    $$ [HoA HoM Hhalf HbPl HoMeta Hretd]
  · iintro ⟨⟨-, -, Hcout⟩, -, Hc, Hr, Hm, HoB⟩
    imod stop_authRelease γa stl T d B.E.RD B.E.adminGate $$ [Hretd Hcout] with HoAuth
    · iframe Hins Hretd Hcout
    ihave Hhalf : backend.bOpen d.γB (1 : Qp).half $$ [Hhalf HoAuth]
    · iapply authOpenM_join B.E.authMode d
      rw [hBam]
      simp only [authOpenM]
      iframe Hhalf HoAuth
    ihave HbPl := backend.bkRPool_shares _ _ _ $$ [HbPl HoMeta HoB]
    · iframe HbPl HoMeta HoB
    icases HbPl with ⟨-, HoPs⟩
    ihave Hw := stop_census_open hCR C.E.γ d srvWindowShare (B.E.Pk d) $$ [HoA HoM Hhalf HoPs]
    · iframe HoA HoM Hhalf HoPs
    imod Hw $$ [Hc Hr Hm] with ⟨Hb1, Hm⟩
    · iframe Hc Hr Hm
    imodintro
    iframe Hb1 Hm
  -- the stop commit's request (`commitReq_freeze`)
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Hcipkg : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  iunfold srvStopChans at Hsch
  icases Hsch with ⟨#HB, #HSC⟩
  iunfold isServerCI at HCI
  icases HCI with ⟨-, #Hci, #Hinv, -⟩
  -- (ledger "Amendment D1 stop path") the stop commit's request at the generation's lock and the server's CI
  -- predicate (`tmFreezeLaw`, at `srvStopChans`' trivial `Pr`/`Hk`, whose freeze certificate is `srvFreezeCert_triv`)
  ihave #Hfc0 := srvFreezeCert_triv (GF := GF) B.γ d.P (fun _ => iprop(True))
  ihave #Hcv0 := srvHeldConv_refl (GF := GF) B.γ
    (batchLockInv B.γ (TMt C.γr.raft.raft.cl tag B.γ.ph d.γB d.P iprop(True) (fun _ => iprop(True))))
  ihave #Hreq := hFz C.γr.raft.raft.cl tag hOn hSave hPut hUR hID hName hSafe TRow.triv B.γ C.ci
    d.γB d.P (mvcc.api.mvccW d.gx) d.be bh lgh hcK (KBReal_claimHk d) hhP st hp.1.1 (srvLink C.γr.raft.raft C.ρ.lw)
    (fun _ => iprop(True)) (fun _ => iprop(True)) qo
    $$ [Hspkg Hbpkg Hschpkg Hcipkg Hbhk HhkAt HB Hfc0 Hcv0 Hci Htp Hinv]
  · iframe #
  -- the KV at the store's handle
  icases Hkv with ⟨%kv, #Hkva, #HisKV, %HkvE⟩
  -- `s.Cleanup()`
  iapply wp_fupd
  wp_apply hCl C.s lp kv C.E.γ srvWindowShare (B.E.Pk d) stl iprop(auth.tpAdmin stl (.on γa) ∗ auth.closeIn (.on γa) T)
      iprop(auth.tpAdmin stl (.on γa) ∗ auth.authShutM (.on γa) ∗ auth.closeOut (.on γa) T) iprop(True) C.E.γbe C.E.γlv d
      (DFrac.own (1 : Qp).half.half.half) (mvcc.api.mvccW d.gx)
      (batchLockInv B.γ (TMt C.γr.raft.raft.cl tag B.γ.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) (fun _ => iprop(True)) (fun _ => iprop(True)) (batchLockInv B.γ (TMt C.γr.raft.raft.cl tag B.γ.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) iprop(True) v.compactor (applyThreadOpt B.γ qo st) (freezeYOpt B.γ qo st)
    $$ [Hlst Hop Hrs HmB Hbr Hbe Hg Hlv Hwand Hst Htpa Hcin]
    as ⟨-, HmB, -, -, -, HY, %D, Hsv, Hfile⟩
  · iframe Hlpa Hlst Hkva HisKV Hop Hrs HmB Hstla Hacl Htpa Hcin Hbr Hbe Hg Hlv HB HSC Hwand Hst Hreq Hcpa Hcpok
  -- the image's auth buckets: the observation on the stopped lock's buckets
  ihave ⟨Hsv, %habD⟩ := stop_authObs d (mvcc.api.mvccW d.gx)
    (batchLockInv B.γ (TMt C.γr.raft.raft.cl tag B.γ.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) RL D sa $$ [Hsv HRL]
  · iframe Hsv HRL Hlaw
  -- the stopped backend's data: the image of the applied log at `ai`
  have hci : ciEff B.γ st.k = ai := by
    obtain ⟨-, -, hJ, hle, -⟩ := hp
    rcases hJ with h | ⟨-, h⟩
    · rw [h, hc00] at hle ⊢; word
    · word
  have hRB : ∀ n ∈ restBuckets, d.P.RB n = true := fun n hn => by
    simp [mvcc.KBReal.P, hn]
  iunfold srvRestRpM at HRs
  icases HRs with ⟨HRs, Hclh, -⟩
  -- (claim tie step 4, A3) the apply thread's half of the backend's claim ghost, for the stop's observation
  ihave Hclh := (apply.claimHalf_split _ _).1 $$ Hclh
  icases Hclh with ⟨-, Hck, -⟩
  ihave Hck : dghostVar (GF := GF) B.γ.ph.ck (DFrac.own apply.claimFrac38) (srvClaimM C.γr G) $$ [Hck]
  · rw [← hγck]; iexact Hck
  ihave ⟨%f, %Hfb, HRs, -, -, -⟩ := srvRestRpMB_open B.E C.γr G rG $$ HRs
  obtain ⟨secured, hRO, -⟩ := hRO
  rw [hRO]
  iunfold srvRestOwnAtH at HRs
  icases HRs with ⟨Hro, -⟩
  iunfold srvRestOwnAt at Hro
  icases Hro with ⟨Hrc, Hrn', -, -⟩
  -- the image's buckets are the model's at `G` (inside the window: the replay changes only the
  -- members)
  rw [restLeasesWith_bk_congr f (srvIds B.E (appliedTableM C.γr G).ids) _
    (restModel C.γr.kv.c0 C.γr.raft.raft.boot (C.γr.raft.pre ++ G)) hbk]
  -- the store's part (ledger "Amendment D1 run row at stop": the row's stop `hRowS`, with the window share and the
  -- row's quarter; `mvccImage_stop.law` at the default row)
  ihave HmB : mvcc.api.mvccBackend C.E.γ srvWindowShare (mvcc.api.etcdStorage d)
      (batchLockInv B.γ (TMt C.γr.raft.raft.cl tag B.γ.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) $$ [HmB]
  · rw [← hPk]; iexact HmB
  imod srvApi.stopImageWith Hp Hr iprop(rowOwn C.E.γ d ∗ mvcc.api.mvccBackend C.E.γ srvWindowShare
      (mvcc.api.etcdStorage d)
      (batchLockInv B.γ (TMt C.γr.raft.raft.cl tag B.γ.ph d.γB d.P iprop(True) (fun _ => iprop(True)))))
    B.E.Nx B.E.Cp B.E.kv C.E.γ B.E.γs x.log x.crev d
    (batchLockInv B.γ (TMt C.γr.raft.raft.cl tag B.γ.ph d.γB d.P iprop(True) (fun _ => iprop(True))))
    (hRowS B.E.kv C.E.γ d _) D
    $$ [Hks Hws HmB Hown Hsv] with ⟨-, -, Hsv, %Hre, %u, #Him⟩
  · iframe Hks Hws Hsv; iframe HmB Hown
  -- the server's parts (the window's observation on the stopped lock's pieces)
  -- (#90 pg64) the server's minimum lease TTL its KV names' (`isServerM_mt`)
  ihave %hmtB := isServerM_mt C.s B.γ C.ci B.TM B.E C.ρ C.γr (CIP := CIPc C.γr.raft.raft.cl) (HkS := HkS)
    (TMs := TMt C.γr.raft.raft.cl tag) (TMh := _) $$ HsrvI
  -- (#102 item 11 stage 2) the backend's value bit, for the stored storage version's row
  ihave #HbitD : backend.hvV (GF := GF) d.γB true $$ []
  · iunfold srvBeRO at HbRO
    icases HbRO with ⟨%_, %_, %_, -, #Hbit, -⟩
    iexact Hbit
  icases stop_obs secured C.γr.raft.raft.cl B.γ B.E C.γr ai G d f st (mvcc.api.mvccW d.gx) D hcK hRB hci Hfb
    (srvClaimM C.γr G) hmtB qo (TMt C.γr.raft.raft.cl tag) (hOb _ tag) $$ [HY Hrc Hrn' Hsv Hck] with ⟨%hobs, #Hpo⟩
  · iframe HY Hrc Hrn' Hsv Hck HbitD
  ihave #Hmi : mergedImgM (GF := GF) B.E.authMode B.E.lg C.γr ai G x.log x.crev D $$ []
  · iunfold mergedImgM
    isplitr
    · ipureintro; exact ⟨hobs.1, hobs.2.1, hobs.2.2.1, Hre, hobs.2.2.2⟩
    isplitr
    · iexists u; iexact Him
    iexact Hpo
  -- the KV names' start values
  iunfold kvRunM at Hkr
  iunfold kvRunAtOn at Hkr
  icases Hkr with ⟨Hka, %hk0⟩
  iunfold isServerApplyAll at Hsa
  icases Hsa with ⟨%wt0, %msc, %sc, -, -, -, -, -, -, -, -, -, -, -, -, %Hlog0⟩
  have hc0' : C.γr.kv.c0 = W64 0 := hk0.1.trans hc00
  -- the stop is done; its image is handed back at auth off only (`srvStopImage`)
  by_cases hoff : C.ρ.rd.kv.au = false
  rotate_left
  · imodintro
    unfold ncfupd
    iintro Hnc
    imodintro
    iframe Hnc
    iapply HΦ
    iunfold srvStopImage
    iintro %h
    exact absurd h hoff
  have hau : C.γr.kv.au = false := by rw [← hρ]; exact hoff
  imod stop_imageAt C.s B.γ C.ci B.TM B.E C.ρ C.γr γa ai G x sa D hBam hau ⟨hc0', Hlog0⟩
    (CIP := CIPc C.γr.raft.raft.cl) (HkS := HkS) (TMs := TMt C.γr.raft.raft.cl tag)
    (TMh := SrvLent.tmhOpt none (TMt C.γr.raft.raft.cl tag) (fun _ => TMt C.γr.raft.raft.cl tag)) $$ [HsrvI Hka]
    with ⟨Hka, %himg, ⟨%u', #Him'⟩, #Hpair⟩
  · iframe HsrvI Hka Hmi
    ipureintro; exact habD
  iunfold kvAppliedOn at Hka
  icases Hka with ⟨Hka, -⟩
  iunfold kvAppliedLOn at Hka
  icases Hka with ⟨#HA, -⟩
  -- raft's names: the raft wrapper's
  ihave #Hrn' := Hrn
  iunfold isRaftNode at Hrn'
  icases Hrn' with ⟨%_, %_, %_, %_, %_, %_, %_, %_, %_, %_, %_, %_, %_, %_, %_, #Henv, -⟩
  iunfold rnEnvOk at Henv
  icases Henv with ⟨-, %hraft, -⟩
  have hγ : C.γr.raft.raft = C.rn.node := by rw [← hEr.2.1]; exact hraft.1
  have hpre' : C.γr.raft.pre = [] := by rw [← hEr.2.1, hraft.2.1, hpre]
  have hai : uint.nat ai = G.length := by
    have h1 := hp.2.2.2.2.2.1; rw [hai0] at h1; word
  -- the bootstrap log applied (the stop request's evidence)
  ihave #Hrl' := Hrl
  iunfold srvRaftLogInv at Hrl'
  icases Hrl' with ⟨-, #Hcl, -⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨#Hiscl, -, -, #Hrfit, -, -, -, -, %HbL, -⟩
  iunfold srvBootApplied at Hba
  icases Hba with ⟨%vb, #Hvb, %hvb⟩
  rw [hρ] at hvb
  iunfold appliedAtLeast at Hvb
  iunfold srvAppliedOwn at Hao
  icases Hao with ⟨Hao, -⟩
  rw [hρ]
  ihave %hle := monoNatLbOwn_valid C.γr.applied _ _ _ $$ Hao Hvb
  have hboot : C.γr.raft.raft.boot.length ≤ G.length := by rw [← hai]; omega
  -- the configuration point
  imod stop_imageConf C.γr.raft C.γr.kv G D ai hpre' hai hc0' hboot himg.1
    $$ [Hrl HA] with ⟨#Hconf, %hconf⟩
  · iframe Hrl HA
  -- the registry's authority and the WAL's files
  icases srvStop.image_inputs C.s cfg C.rn dd $$ [Himp Hdd] with ⟨⟨%M, HM, HMc⟩, ⟨%st', #Hst', %hwd⟩, Hwarea, HrDirs, Hdf⟩
  · iframe Himp Hdd
  iunfold rnWalClosed at Hwc
  icases Hwc with ⟨%st2, #Hst2, Hw⟩
  iunfold rnWalClosedW at Hw
  icombine Hst' Hst2 gives %hsteq
  subst hsteq
  icases Hw with ⟨%cidw, %Hsw, Hw, ⟨%Hidx, %Hcl, %Hcm, %Hsp⟩, #Hdang⟩
  -- (2026-11-27, the restart axiom's review R2) the records' read facts I1-I4 (`walReadFacts`), which
  -- the restart's contract takes: I1, I4 of the files' read; I3 from raft's durable log at `S`
  -- (`raftState_logView`); I2 from the cluster's room (`raftState_lastFits`; `StopReadFacts.lean`)
  icases walFilesAt_readShape _ _ _ σ _ true $$ Hw with ⟨Hw, %Hshape⟩
  ihave Hrst : raftState C.γr.raft.raft.cl C.rn.id S $$ [Hrst]
  · rw [hγ]; iexact Hrst
  imod (letI : StorageModel GF := srvStor C.γr.raft.raft;
    raftState_logView C.γr.raft.raft.cl C.rn.id S srvClusterN) $$ [Hrst] with ⟨Hrst, %fp, %Hlv, -, -⟩
  · iframe Hrst Hiscl
  imod raftState_lastFits C.γr.raft.raft.cl srvClusterN C.rn.id S ⊤ $$ [Hrst] with ⟨Hrst, %Hlast⟩
  · iframe Hrst Hrfit
  have hwrf : walReadFacts σ := walReadFacts_of_stop S σ fp hσ.1 Hshape Hlv.1.1 Hlv.2.2 Hlast
  ihave Hrst : raftState C.rn.node.cl C.rn.id S $$ [Hrst]
  · rw [← hγ]; iexact Hrst
  -- (wal-link L3) the WAL's files at its directory, (P2) the data directory's dedicated one (`srvFiles`' form)
  -- (P8, 2026-11-25) as the image takes them (`srvFilesC`: the WAL's files without the synced mark)
  -- (AR-10 graceful rows, step 4, 2026-12-03) nothing purged, (2026-12-28) not torn (`walFilesR`: `Close`'s clean tag)
  ihave Hw := walFilesAt_walFilesR _ _ _ _ _ Hidx Hcl Hcm Hsp $$ Hw
  -- (AR-10 graceful rows, 2026-12-03) named at the raft wrapper's WAL area, where the stop's slot keeps the
  -- area's share
  ihave Hw : iprop(∃ cid : w64, ⌜C.rn.wal.h.toWalA.dir = srvWalDirOf dd⌝ ∗
      walFilesR C.rn.wal.h.toWalA C.rn.id cid σ Hsw) $$ [Hw]
  · iexists cidw
    isplitr
    · ipureintro; exact hwd
    iexact Hw
  -- the backend's file
  iunfold srvDataDir at Hdd
  icases Hdd with ⟨#Hdd1, -⟩
  icombine Hdd1 Hdd2 gives %hddeq
  subst hddeq
  icases Hfile with (Hcd | %hbad)
  rotate_left
  · exact absurd hdisk.2.2.2 hbad
  iunfold backend.bClosedM at Hcd
  -- (S5) the closed backend's inode, at the claim on the backend path: the file there
  ihave Hfh := backend.bPath_join d.γB.db (config.backendPathOf dd) D $$ [Hpath Hcd]
  · iframe Hpath Hcd
  -- (row 3, 2026-11-28) the files at their history
  -- (item 3, 2026-11-28) with the history's dangling snapshot records valid (`rnWalClosedW`'s)
  -- (AR-10 graceful rows, 2026-12-03) at the WAL's area, with the area's share (the stop's slot's)
  ihave Hfc : iprop(∃ (Hs : WalHist) (a : WalA GF), srvFilesRA dd C.rn.id σ Hs D a ∗
    (∃ qp, walAreaHeld a qp) ∗ walDanglingValid C.rn.node.cl (C.rn.node.snapLoc C.rn.id) Hs)
    $$ [Hw Hfh Hwarea]
  · iexists Hsw, C.rn.wal.h.toWalA; iframe Hdang Hwarea; iunfold srvFilesRA; iframe Hw Hfh
  -- the image, (2026-12-28) the snapshot directory's shares all back: a restart can pin the directory again
  imodintro
  unfold ncfupd
  iintro Hnc
  rw [hγ] at hloc
  imod srvSnapSlot_join C.rn.node C.rn.id (config.snapDirOf dd) γdo hloc ⊤ (fun _ _ => CoPset.mem_full)
    $$ Hdf Hsh1 Hsh2 Hnc with ⟨Hnc, Hdf, Hall⟩
  rw [← hγ] at hloc
  imodintro
  iframe Hnc
  iapply HΦ
  iunfold srvStopImage
  iintro -
  iunfold srvDiskImage
  iexists S, σ, ai, G, D, Membership.simple C.γr.raft.raft.cfg, M
  iunfold srvDiskImageAt
  rw [hρ] at *
  rw [← hγ]
  have h1 := hp.2.2.2.2.2.1
  have h3 := hσ.2
  rw [hpre] at h3
  ihave Hσc := wal.stopImage_intro _ S σ ai hσ.1 (by simp at h3; omega) hwrf
    $$ [Hσc Hdag]
  · iframe Hσc Hdag
  -- (AR-10 graceful rows, 2026-12-03) with the data and member directories (the stop's slot's)
  iframe Hvac Hrst HA HM HMc Hfc HrDirs Hconf Hσc
  isplitr
  · ipureintro; exact ⟨rfl, hc0'⟩
  isplitr
  · ipureintro
    -- (claim tie A3 G2(a)) the stored claim, `stop_obs`'s (auth off: `srvClaimM` the log's through the prefix)
    refine ⟨by rw [hk0.2]; exact h1, himg.1, himg.2, ?_⟩
    refine ⟨?_, hobs.2.2.2.2⟩; rw [hobs.2.2.2.1, hpre', List.nil_append]; rfl
  isplitr
  · iexists u'; iexact Him'
  isplitr
  · iexact Hpair
  isplitr
  · ipureintro; rw [HbL]; omega
  isplitr
  · ipureintro; exact hconf
  -- (restart S6a) the snapshot directory: the apply thread's counter, at most past the ghost index
  -- (route (C), 2026-11-13: `srvSnapOwn` is at the ghost index `ai`; until then at Go's `ai0g ≤ ai`)
  -- (restart S6a-2) its paths the data directory's: the snapshotter's (`srvSnapRO`'s, from
  -- `bootOk`'s `Hssp`) at the configuration's `DataDir`, which is the stop's `dd`
  icombine Hdd1 Hddo gives %hddo
  iexists γdo, γm, cm
  isplitr
  · ipureintro; exact hloc
  -- (R3-34) the snapshot row's first case: the WAL's snapshot at or below the backend's index;
  -- (R3-37) or, its base above the backend's index, the second: its `.snap.db` saved (`walBaseIn`)
  isplitr
  · iunfold snapRowB2
    iunfold walBaseIn at Hbi
    icases Hbi with (%hb | #Hss)
    · ileft; ipureintro
      try rw [hpre] at hb
      exact ⟨by simp at hb; omega, by omega⟩
    · by_cases hbi : σ.b ≤ uint.nat ai
      · ileft; ipureintro; exact ⟨hbi, by omega⟩
      · iright
        iunfold snapSavedAt at Hss
        have hlocA : C.γr.raft.raft.snapLoc C.rn.id = some γdo := by
          first | exact hloc | (rw [hγ]; exact hloc) | (rw [← hγ]; exact hloc) | simpa [hγ] using hloc
        ihave #Hsv := Hss $$ %γdo %hlocA
        iexists σ.base.index'
        isplitr
        · ipureintro; exact ⟨rfl, by omega⟩
        iframe Hsv
        ileft; ipureintro; omega
  isplitr
  · -- (F1 option 2, 2026-12-04) a graceful stop's handle: the open one
    rw [show (fun j : w64 => monoNatLbOwn (GF := GF) γm (uint.nat j + 1)) = snapRmM γm from rfl]
    first | (rw [hddo]; iexact Hsdinv) | (rw [← hddo]; iexact Hsdinv)
  -- (row 6b-2) with the defragmentation names, the stop slot's
  iframe Hdf Hall Hγm

end proof

end EtcdGrove
end Perennial
