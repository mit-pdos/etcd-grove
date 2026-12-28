/-
**`applySnapshot`'s code past the empty case** (D22 receiver epochs, S8d, 2026-10-26;
`notes/snapshot-s8-plan.md`): `applySnapshot_walk`, the walk through the code from the spec's
premises to `snapWalkPost` (`SnapApplyDefs.lean`).
-/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRecoverDomain
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapLink
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyThreadQ

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.ApiLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaReadAnyBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__loadLeaseClaim
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseDemote
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AlarmGet
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackendPlain
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkClose
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WinTieLink
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.ClientLaws
-- (the lease-expiry plan's step 2) the range deleter's argument, `traceutil.TODO()`
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.TODO
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashSteps
-- (D1) the generic creation law `snapCreateLawTM` and its `metaTMR` instance
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CISaved

@[expose] public section

set_option linter.unusedSectionVars false
-- (perf, 2026-12-16) the unused-variables linter walked this file's long proofs for seconds on the build's critical path
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api (mvccLeases)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}


/-- (d6 round (B) B2, gap (ii)) **`ci.SetBackend(newbe)` at the server's link** (`ci_swap_auRL` at `SetBackend`'s
linearization point, as `wp_ci_swapR`): the caller's wand moves the link from the old state to the new one and hands out
`X`. -/
theorem wp_ci_swapRL {CP : w64 → w64 → w64 → IProp GF} (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (γ : ApplyNames) (ci : Loc) (s s' : ApplyState) (π' : ApplyPhys) (j : Nat) (γc : GName)
    (b be : GoInterface) (rt : w64)
    (hk' : s'.k = W64 0) (hps' : s'.pending = false) (hok : stOk (γ.withPh π') s')
    (hle : uint.Z (ciEff γ s.k) ≤ uint.Z π'.m0.1) (Lk : TLink GF) (X : IProp GF) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
        isCI ci γ.ci CP ∗ inv applyN (consInv γ TRow.triv Lk) ∗ bootEnded γ ∗ applyThread γ s ∗
        ciOwner ci b ∗ ciRaftTerm γ.ci rt ∗
        ghostVar π'.mt (1 : Qp).half π'.m0.1 ∗ dghostVar π'.wr (DFrac.own 1) false ∗ lsOwn π' ∗ token γc ∗
        monoListIdxOwn γ.fut j (π', γc) ∗ (lsOwn π' -∗ consLk γ Lk s ==∗ consLk (γ.withPh π') Lk s' ∗ X)) -∗
      (applyThread (γ.withPh π') s' ∗ applyRegd (γ.withPh π') ∗ futStash π' ∗ ciOwner ci be ∗ ciRaftTerm γ.ci rt ∗ X -∗
        Φ #()) -∗
      WP (App (Val (ci @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty @!! go!"SetBackend"))
        (Val #be)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, #Hend, Hst, Hown, Hrt, Hmt, Hwr, Hls, Htc, #Hidx, HW⟩ HΦ
  ihave #Ht : iprop(□ (TRow.triv (GF := GF)).IR s'.eff s'.p) $$ []
  · imodintro; itrivial
  iapply (hSB ci γ.ci CP b be rt) $$ [Hown Hrt] [HΦ Hst Hmt Hwr Hls Htc HW]
  · iframe Hpkg Hci Hown Hrt
  iapply ci_swap_auRL (Rw := TRow.triv) γ s s' π' j γc (iprop(ciOwner ci be -∗ ciRaftTerm γ.ci rt -∗ Φ #())) hk' hps' hok hle
    Lk X $$ Hinv Ht Hend Hst Hmt Hwr Hls Htc Hidx HW
  iintro Hst Hreg Hfs HX Hown Hrt
  iapply HΦ
  iframe

/-- (d6 round (B) B2, gap (ii)) **The lend halves out of `srvBeOwnLentFull`** (its last two conjuncts), and back. -/
theorem srvBeOwnLent_lend (s : Loc) (E : apply.AEnv GF) (γw : GName) :
    srvBeOwnLentFull (GF := GF) s E γw ⊢ lendHalf γw false ∗ unbumpWit γw ∗
      (lendHalf γw false -∗ unbumpWit γw -∗ srvBeOwnLentFull s E γw) := by
  iintro H
  iunfold srvBeOwnLentFull at H
  icases H with ⟨%d, %Hd, Hbe, Hg, #Hro, Hpl, Hrt, Hlv, #Hsh, Hlh, Hub⟩
  iframe Hlh Hub
  iintro Hlh Hub
  iunfold srvBeOwnLentFull
  iexists d
  iframe Hbe Hg Hro Hpl Hrt Hlv Hsh Hlh Hub
  ipureintro; exact Hd

/-- (d6 round (B) B2, gap (ii)) **The relink inside the protocol's invariant** (`srvLink_relink_restore` at the apply thread's
state `s1`, which the invariant's half agrees on): after the snapshot's `KV.Restore`, with what the swap lent and the restored
mirror's eighth, the link is re-formed and the apply thread's lend half comes back at `false`. -/
theorem snap_relinkQ (γ : ApplyNames) (q : Qp) (s1 : ApplyState) (γr : ReadNames) (γw : GName)
    {Lk : TLink GF} (hlk : SnapLink γr γw Lk) (nm : SrvLate) (n : Nat)
    (A' : List EntryModel) (pd : Option (List mvcc.Change))
    (hn : n ≤ uint.nat s1.p) (hok : ixLinkOk s1 (uint.Z nm.ai0 + A'.length)) (he : s1.eff = s1.p) :
    inv applyN (consInv (GF := GF) γ TRow.triv Lk) ⊢ lentOut γw nm n -∗
      ghostVar nm.γs.st (1 : Qp).half.half.half (kvModel nm.γk A', pd) -∗ srvRLogLb (lateRN γr.raft.raft nm) A' -∗
      -- (2026-12-14, #92 7705547907) the incoming backend's claim slot
      lpSlotN γr.raft.raft nm γ.ph s1 -∗
      applyThreadQ γ q s1 ={⊤}=∗ applyThreadQ γ q s1 ∗ lendHalf γw false := by
  iintro #Hinv Ho Hm #Hlb Hsl Hst
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_openQ (Lk := Lk) γ q $$ [$Hi $Hcu] with
    ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hrest⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  imod hlk.restore γ nm n s1 A' pd hn hok he $$ [$Ho $Hm $Hlb $HL $Hsl] with ⟨HL, Hlh⟩
  imod Hclose $$ [Hci Hr HL Hk Hs Hrest] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s1 s1 mi w (Int.le_refl _) s1.eff s1.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir HL
    ileft
    iunfold consInvAt
    isplitl [Hk]
    · iexact Hk
    isplitl [Hs]
    · iexact Hs
    iexact Hrest
  imodintro
  iframe Hlh
  iunfold applyThreadQ; iframe Hst Hcu

/-- The ordinary walk retains its half of the current names. -/
theorem snap_relink (γ : ApplyNames) (s1 : ApplyState) (γr : ReadNames) (γw : GName)
    {Lk : TLink GF} (hlk : SnapLink γr γw Lk) (nm : SrvLate) (n : Nat)
    (A' : List EntryModel) (pd : Option (List mvcc.Change))
    (hn : n ≤ uint.nat s1.p) (hok : ixLinkOk s1 (uint.Z nm.ai0 + A'.length)) (he : s1.eff = s1.p) :
    inv applyN (consInv (GF := GF) γ TRow.triv Lk) ⊢ lentOut γw nm n -∗
      ghostVar nm.γs.st (1 : Qp).half.half.half (kvModel nm.γk A', pd) -∗ srvRLogLb (lateRN γr.raft.raft nm) A' -∗
      lpSlotN γr.raft.raft nm γ.ph s1 -∗
      applyThread γ s1 ={⊤}=∗ applyThread γ s1 ∗ lendHalf γw false :=
  snap_relinkQ γ (1 : Qp).half s1 γr γw hlk nm n A' pd hn hok he

/-! ### (D1, 2026-12-14) The walk's laws over the server's CI predicate, hook predicate and lock families

`applySnapshot_walk` is generic in the CI pair predicate `CIP`, the hook predicate `HkS` and the two generations' batch-lock
data families (`TMo`, the old backend's; `TMn`, the new one's). What it used of the defaults' definitions is stated as
laws, each with its default at `srvCIP`/`hookSpec`/`metaTMR`. A law that needs callee specs takes them as premises, so its
default names only global constants (an autoParam cannot name the walk's earlier binders). -/

/-- (D1 (a)) **The new names' hook**: `s.getTxPostLockInsideApplyHook()` at the server's CI predicate `CIP` returns a hook
meeting `HkS` at the new generation's lock data `TMn π γB P`. Default: `getTxPostLockInsideApplyHook.spec`. -/
def snapHookLaw (cl : Cluster) (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF) (TMn : TMFam GF) : Prop :=
  EtcdServer.getTxPostLockInsideApplyHook.spec (GF := GF) (hG := hG) →
  ∀ (s : Loc) (γ : ApplyNames) (ci : Loc) (γr : SrvRaft) (γw : GName) (π : ApplyPhys) (γB : backend.BNames)
    (P : backend.BParams),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerCI s γ ci cl TRow.triv (srvLink γr γw) CIP }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"getTxPostLockInsideApplyHook"))
      (Val #()))
  {{ (g : GoFunc), RET #g; ⌜g ≠ func.nil⌝ ∗ HkS γ ci cl (TMn π γB P iprop(True) (fun _ => iprop(True))) γw #g }}

theorem snapHookLaw_default (cl : Cluster) :
    snapHookLaw (GF := GF) (hG := hG) cl (srvCIP cl) hookSpec (@metaTMR _ _ _ _ _ cl) :=
  fun h s γ ci γr γw π γB P => h s γ ci cl (metaTMR cl π γB P) γr γw

/-- (D1 (e)) **The hooks' contract for the backend `applySnapshot` opens** (`hooksOk_server_fut`'s statement at the
server's CI predicate `CIP` and the new generation's lock data `TMn`). Default: `hooksOk_server_fut`. -/
def snapHooksLaw (cl : Cluster) (CIP : GName → GName → w64 → w64 → w64 → IProp GF) (TMn : TMFam GF) : Prop :=
  storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG) →
  consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG) →
  backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG) →
  backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG) →
  schema.bucket.ID.spec (GF := GF) (hG := hG) →
  schema.bucket.Name.spec (GF := GF) (hG := hG) →
  schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG) →
  ∀ (γA : ApplyNames) (π0 : ApplyPhys) (ci : Loc) (P : backend.BParams) (W : backend.BNames → IProp GF)
    (bh lgh : Loc), ciKeys P → storage.hooksParams P → ∀ (Lk : TLink GF),
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty,
          #ci⟩ lgh ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA TRow.triv Lk) ⊢
      backend.hooksOk P W
        (fun γB => batchLockInv (γA.withPh (futPhys π0 γB))
          (TMn (futPhys π0 γB) γB P iprop(True) (fun _ => iprop(True))))
        (storage.hooksIface bh)

theorem snapHooksLaw_default (cl : Cluster) :
    snapHooksLaw (GF := GF) (hG := hG) cl (srvCIP cl) (@metaTMR _ _ _ _ _ cl) :=
  fun hOn hSave hPut hUR hID hName hSafe γA π0 ci P W bh lgh hP hH Lk =>
    hooksOk_server_fut (Rw := TRow.triv) hOn hSave hPut hUR hID hName hSafe cl γA π0 ci P W bh lgh hP hH Lk

/-- (D1 (b)) **The reload's CI predicate**: the image's committed pair `(j, tI)`, loaded at the raft term's mirror
`rt ≠ 0` with its certificate `RtC j rt` and the published late names, meets `CIP`. Default (`srvCIP`): the pair and
`rt ≠ 0`. -/
def snapReloadLaw (cl : Cluster) (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (RtC : w64 → w64 → IProp GF) (lw : GName) (γr : ReadNames) (E : apply.AEnv GF) : Prop :=
  ∀ (greg gdn : GName) (j tI rt : w64), rt ≠ W64 0 →
    (iprop(□ srvCIPair cl j tI ∗ □ RtC j rt ∗ srvLatePub lw γr E) : IProp GF) ⊢ CIP greg gdn j tI rt

theorem snapReloadLaw_default (cl : Cluster) (RtC : w64 → w64 → IProp GF) (lw : GName) (γr : ReadNames)
    (E : apply.AEnv GF) : snapReloadLaw (GF := GF) cl (srvCIP cl) RtC lw γr E := by
  intro greg gdn j tI rt hrt
  iintro ⟨#Hp, -, -⟩
  iunfold srvCIP
  isplitl
  · iexact Hp
  ileft; ipureintro; exact hrt

/-- (D1 (d)) **The creation step of the backend `applySnapshot` opens** at the new generation's lock data `TMn`
(`snapCreateLawTM` at the trivial rows). Default: `snapCreateLawTM_metaTMR`. -/
def snapCreateLaw (cl : Cluster) (TMn : TMFam GF) : Prop :=
  ∀ (γA : ApplyNames) (π0 : ApplyPhys) (P : backend.BParams) (D : backend.Data) (W : IProp GF) (Lk : TLink GF),
    metaIs D π0.m0 → metaRaftTermOf D = π0.rk0 → ciKeys P → π0.rs = γA.ci.rs →
    ⊢ snapCreateLawTM cl TMn γA π0 P D W Lk (fun _ => iprop(True)) (fun _ _ => iprop(True))
      (fun _ _ => iprop(True))

theorem snapCreateLaw_default (cl : Cluster) : snapCreateLaw (GF := GF) cl (@metaTMR _ _ _ _ _ cl) :=
  fun γA π0 P D W Lk hm hr hP hrs => snapCreateLawTM_metaTMR cl γA π0 P D W hm hr hP hrs Lk _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`applySnapshot`'s code, past the empty case** (S8d): from its premises to `snapWalkPost`.
(Strict M1, 2026-11-06: the store restored by `KV.Restore.contract` at its dynamic type
(`shapes.law`), its precondition `restoreArgs_holds`'s; the new backend opened for it by
`etcdStorage_open.law` at the registration `mvccW_alloc.law` gives; until then mvcc's internal
`watchableStore.Restore` over the backend's own specs.)
(The mvcc merge, 2026-11-06: `lean`'s walk (the auth-on pair's mode-generic walk, P6.2; the
lease-expiry plan's `Recover` of the image's records; R2b-3c/3d's stop channels and file) with
strict M1's store part over the API; R4, 2026-11-07: checked, the store restored at `Recover`'s
live set `Lr` (the image's history attaching no lease, `hnl`), the deleter rebuilt from
`KV.Write.contract`.) -/
theorem applySnapshot_walk [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hIES : IsEmptySnap.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hLLC : EtcdServer.loadLeaseClaim.spec (GF := GF) (hG := hG))
    (hLD : EtcdServer.leaseDemote.spec (GF := GF) (hG := hG))
    (hRTx : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hrRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hrRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hrUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hGI : raftpb.SnapshotMetadata.GetIndex.spec (GF := GF) (hG := hG))
    (hGT : raftpb.SnapshotMetadata.GetTerm.spec (GF := GF) (hG := hG))
    (hOSB : storage.OpenSnapshotBackend.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hBUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    -- (strict M1) mvcc's laws
    (Hp : mvcc.api.persistent.law (GF := GF)) (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := GF)) (hOpen : mvcc.api.etcdStorage_open.law (GF := GF))
    (hRest : mvcc.api.backendRest_open.law (GF := GF))
    (hj : mvcc.api.mvccBackend_join.law (GF := GF))
    (s ep ap sn : Loc) (sv : SnapshotM) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (ai at0 dsi : w64) (nc : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (ss hk : Loc)
    (hi : uint.Z ai < uint.Z sv.Metadata'.Index')
    (d : mvcc.KBReal) (D : backend.Data) (lgh : Loc)
    (hkb : E.BkTie = srvBkTie d)
    (hdbo : storage.dbOpensOk) (hsop : storage.snapOpensOk)
    (hP : d.P.Wf ∧ d.P.limit = storage.openLimit cfg ∧ ciKeys d.P ∧ storage.hooksParams d.P)
    (hmmap : storage.openMmapOk cfg) (hdd : cfg.DataDir'.length < 2 ^ 60)
    (tI : w64) (hmeta : metaIs D (sv.Metadata'.Index', tI))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (st : ApplyState) (b : GoInterface)
    (hle : uint.Z (ciEff γ st.k) ≤ uint.Z sv.Metadata'.Index')
    (hp : uint.Z st.p ≤ uint.Z sv.Metadata'.Index')
    (hLR : lease.lessor.Recover.applyDomain (GF := GF) (hG := hG))
    (al ast lp cl : Loc) (x : apply.ApplyKV) (A : List EntryModel)
    (hRO : srvRestShape E d.γB cl (srvObjsOn al ast lp cl d.be (membership.memUrls (memBoot γr.raft.raft.boot))))
    -- (P6.2, 2026-11-03, F9) a mode the server runs in, in place of `hoff`; `Recover` with auth on
    (hany : E.authMode ≠ .any) (hon : E.authMode.isOn = true)
    (hRecOn : E.authOn = true → authRecoverOn.spec (GF := GF) (hG := hG))
    -- (the lease-expiry plan's S2–S4, Probe 4, 2026-11-05) the image's lease records `recs`, which
    -- `Recover` restores at the mode `mono` (`Lr` their ids in the caller's order, `reqOf` their
    -- requests), the apply thread's halves of the live set at `L0` and of the ever set at `U`; in a
    -- cluster that grants none, no record, the revocable mode (until then the bucket empty)
    (mono : Bool) (recs : List (w64 × w64 × w64)) (U : List w64) (reqOf : w64 → w64)
    (Lr L0 : List w64)
    (hbe0 : backend.bktEnts (((backend.rbData d.P D).lookup go!"lease").getD ∅) =
      recs.map lease.leaseRecEnc)
    (hrmono : mono = true → ∀ id ∈ L0, id ∈ recs.map (·.1))
    (hrUL : mono = false → ∀ id ∈ recs.map (·.1), id ∈ U → id ∈ L0)
    (hmlg : mono = true → E.lg = true)
    (hreq : ∀ x ∈ recs, sint.Z (reqOf x.1) ≤ sint.Z x.2.1) (hperm : Lr.Perm (recs.map (·.1)))
    (hrem : ∀ x ∈ recs, x.2.2 = W64 0)
    -- (2026-12-09) the records' TTLs at most `MaxLeaseTTL` (`imageLeasesAtT_recs`; `Recover`'s premise)
    (hcap : ∀ x ∈ recs, sint.Z x.2.1 ≤ 946080000)
    (hlgf : E.lg = false → recs = [] ∧ mono = false) (r0 : apply.RestM)
    -- (strict M1, 2026-11-06) the KV at the applied `A`'s model (`kvApplied`'s; the mvcc merge: by
    -- the auth mode), the image recording an unfinished compaction iff `u`. Until then the store's
    -- internals: the watch flag, `watchableStore.Restore` over the backend's own specs, the restored
    -- log `R`, its key image at the records `r`.
    (u : Bool) (hxA : x.log = kvModel γr.kv A ∧ x.crev = crevOf γr.kv A)
    (hbr : mvcc.bridgeParams d.P)
    (hGTP : EtcdServer.getTxPostLockInsideApplyHook.spec (GF := GF) (hG := hG))
    (hSTP : backend.backend.SetTxPostLockInsideApplyHook.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (γp : WTNames) (hrbw : receiptBound GF ≤ 2 ^ 60)
    (stp : Loc) (γd γt : GName) (img : w64 → backend.Data → IProp GF) (nt : Nat)
    (hnt : nt ≤ uint.nat sv.Metadata'.Index' + 1)
    (hNAB : schema.NewAlarmBackend.spec (GF := GF) (hG := hG))
    (hAR : v3alarm.AlarmStore.Recover.spec (GF := GF) (hG := hG))
    (halbi : d.P.has mvcc.alarmBI ∧
      d.P.has mvcc.authBI ∧ d.P.has mvcc.authUsersBI ∧ d.P.has mvcc.authRolesBI)
    -- (prove-ps2-members, 2026-11-22) the membership's buckets in the table, for `SetBackend`
    (hmbP : d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI)
    (hlpw : mvcc.leaseParams d.P)
    (hNAuB : schema.NewAuthBackend.spec (GF := GF) (hG := hG))
    -- (P6.2, F9) the image's auth facts by the mode (off, `hauthb`), its log `A'`
    (A' : List EntryModel)
    (halarm : (backend.rbData d.P D).lookup go!"alarm" = some (alarmBk (kvAlarms γr.kv.c0 A')) ∧
      CorruptionCheck.noSpaceOnly (kvAlarms γr.kv.c0 A'))
    (hauthI : snapAuthImgM E.authMode γr d.P D A A') (hAA' : A <+: A')
    (ht : E.lg = true → ∀ id, id ∈ (appliedTableM γr A').ids ↔ id ∈ Lr)
    -- (d6 round (B) B2, Finding 13, proposed) the image's committed log ends at the snapshot's index
    (hiA : uint.Z sv.Metadata'.Index' = uint.Z γr.raft.ai0 + A'.length)
    -- (strict M1, 2026-11-06) the image's state reachable and short (`dbImage`'s `imageStOk`; the
    -- mvcc merge: the model by the mode)
    (hst : imageStOk (kvModel γr.kv A') (crevOf γr.kv A'))
    -- (strict M1's, kept by R4; auth-lease S3a, Draft rev 5 §5) the image's history attaches a key
    -- only to a lease `Recover` restores (`specSnapM`'s `hnl` with the image's records)
    (hnl : ∀ (k : GoString) (id : w64),
      mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γr.kv A')) !! ⟨k⟩ = some id → id ∈ Lr)
    (hNMB : schema.NewMembershipBackend.spec (GF := GF) (hG := hG))
    (hCSB : membership.RaftCluster.SetBackend.spec (GF := GF) (hG := hG))
    (hmemb : ((backend.rbData d.P D).lookup go!"members").isSome ∧
      ((backend.rbData d.P D).lookup go!"members_removed").isSome ∧
      ((backend.rbData d.P D).lookup go!"cluster").isSome)
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG))
    (hCRec : membership.RaftCluster.Recover.spec (GF := GF) (hG := hG))
    (memI : GMap w64 apply.MemberM)
    (himg : membership.clusterImageOk (backend.rbData d.P D) memI)
    -- (B6′, 2026-12-04, coordinator-E #50 7402647883) the image's members the apply thread's in-memory ones
    -- (`r0`'s) by id and peer URLs: `RaftCluster.Recover.spec`'s premise (its named limit: static membership)
    -- (k0, ledger 2026-12-12, (a′)) the image's members' peer URLs the boot members' (the lock's `U`), and at most
    -- `2^62` of them (`Recover`'s premises; until then `hpeer`, the image's peers `r0`'s)
    (hurl : membership.memUrlsOk (membership.memUrls (memBoot γr.raft.raft.boot)) memI) (hmsz : GMap.size memI ≤ 2 ^ 62)
    -- (#84 (ii), 2026-12-05) and voters: `RaftCluster.Recover.spec`'s premise
    (hvoters : membership.allVoters memI)
    -- (#102 item 11, 2026-12-22) the image keeps the cluster version (`Recover.spec`'s `clusterVerTie`)
    (hverk : apply.clusterVerIn r0.bk → apply.clusterVerIn (backend.rbData d.P D))
    (hRAP : rafthttp.Transport.RemoveAllPeers.spec (GF := GF) (hG := hG))
    (hAP : rafthttp.Transport.AddPeer.spec (GF := GF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hMem : membership.RaftCluster.Members.specMem (GF := GF) (hG := hG))
    (γn : NetNames GF) (t : Loc) (c : TrN GF) (rs : trIds) (dir : w64 → List GoString)
    (ps : List w64) (idm : w64)
    (hdir : γn.dir = dir) (hdok : netDirOk dir) (hps : ∀ f, dir f ≠ [] ↔ f ∈ ps)
    (hlid : c.lid = idm)
    (hNUA : EtcdServer.NewUberApplier.spec (GF := GF) (hG := hG))
    (msi : w64) (cs0 : Loc) (fg : GoInterface) (quota : w64) (wad : time.Duration)
    (γnc : NotifyNames)
    -- (wal-link L3, 2026-11-19) the raft node's names and the apply thread's share of the WAL (`Release`'s)
    (γw : RNNames GF) (q : Qp)
    -- (2026-11-01, J8a-5) the alarm store's `Get` with no alarm, after its `Recover`
    (hAG : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG))
    -- (the lease-expiry plan's step 2) the range deleter's argument (the mvcc merge, 2026-11-06:
    -- `lean`'s `watchableStore.Write` and the compacting backend's safe-range specs dropped, the
    -- store's `Write` being `KV.Write.contract` at the handle's type, `shapes.law`)
    (hTODO : traceutil.TODO.spec (GF := GF) (hG := hG))
    -- (auth-lease S4 item 7b F4) outside the no-snapshot mode: the lessor window freed before `Recover`
    (hns : ¬ clusterNoSnap γr.raft.raft.cl)
    -- (keepfix (c) step 1) the raft term's mirror, not 0 (after `applyAll`'s `SetRaftTerm`)
    (rt : w64) (hrt : rt ≠ W64 0)
    -- (the claim tie's ghost, ledger 2026-12-07) the apply thread's half of the claim ghost (at any `cw`), and the
    -- image's stored index the end of its log `A'` (`loadLeaseClaim`'s pin, helper (b))
    (cw : w64) (hiA : uint.Z sv.Metadata'.Index' = uint.Z γr.raft.ai0 + A'.length)
    -- (claim tie step 4, A3) the image's claim key's number the claim of its log (`specSnapM`'s `hcl`)
    (hcl : (claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = srvClaimM γr A' ∧ mvcc.svKeyOk D))
    -- (#90 r48) the apply thread's claim the applied log's (`srvRestRpM`'s half, which the caller lends)
    (hcwA : cw = srvClaimM γr A)
    -- (D1, 2026-12-14) the server's CI pair predicate, hook predicate, the old and the new generation's batch-lock data
    -- families, the reloaded pair's raft-term certificate, and the laws over them; every default the walk's text
    -- until then (`srvCIP`, `hookSpec`, `metaTMR`, `True`)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)]
    (TMo : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl)
    (TMn : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl)
    (RtC : w64 → w64 → IProp GF := fun _ _ => iprop(True))
    (hHk : snapHookLaw (GF := GF) (hG := hG) γr.raft.raft.cl CIP HkS TMn := by exact snapHookLaw_default _)
    (hHks : snapHooksLaw (GF := GF) (hG := hG) γr.raft.raft.cl CIP TMn := by exact snapHooksLaw_default _)
    (hRl : snapReloadLaw (GF := GF) γr.raft.raft.cl CIP RtC ρ.lw γr E := by exact snapReloadLaw_default _ _ _ _ _)
    (hCr : snapCreateLaw (GF := GF) γr.raft.raft.cl TMn := by exact snapCreateLaw_default _) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
       (dghostVar E.γcl (DFrac.own (1 : Qp).half.half) cw ∗ E.LE cw) ∗ srvTag E γr A ∗
       -- (keepfix (c) step 1, #50) the mirror, and the image's stored pair committed: the reload's store
       ciRaftTerm γ.ci rt ∗ □ srvCIPair γr.raft.raft.cl sv.Metadata'.Index' tI ∗
       -- (D1 (b)) the reloaded pair's raft-term certificate (default `True`)
       □ RtC sv.Metadata'.Index' rt ∗
       isServerM s γ ci TM E ρ γr (CIP := CIP) (HkS := HkS) (TMs := TMo) ∗
       taSnapshotAddr ap ↦□ sn ∗ ownSnapM sn DFrac.discard sv ∗
       taNotifycAddr ap ↦□ nc ∗ isNotify2 γnc nc
         (rnSnapSent1 γw.wal γw.walK.γc sv.Metadata'.Index') iprop(True) ∗
       rnWalTokA γw (srvRAddr s) q ∗
       notifyRcvN γnc 0 ∗
       epAppliedIAddr ep ↦ ai ∗ epAppliedTAddr ep ↦ at0 ∗ epDiskSnapAddr ep ↦ dsi ∗
       srvLgReader s ∗ srvBemuReaderAt s E.γbe E.γlv ∗
       srvCfgAddr s ↦□ cfg ∗ zapLoggerOk cfg.Logger' ∗ structFieldRef EtcdServer go!"snapshotter" s ↦□ ss ∗
       structFieldRef EtcdServer go!"beHooks" s ↦□ hk ∗
       snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
       -- (wal-link L2, T1) the file taken from the directory with the removal counter sealed in
       storage.snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') sv.Metadata'.Index') D (monoNatAuthOwn γt 1 nt) ∗
       backend.bPath d.γB.db (config.backendPathOf cfg.DataDir') ∗ srvDfOff E.γbe ∗
       (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
       -- (sweep repairs 1, B4) `ETCD_VERIFY` off (`OpenSnapshotBackend`'s `openPre`)
       ⌜EtcdVerifyOff (GF := GF)⌝ ∗
       storage.isBackendHooks hk
         ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
       applyThread γ st ∗ applyBackend γ ci b ∗
       srvApplyKVM s E ρ.wait γ ρ.lw x (kvAuth γr.kv A) ∗ E.RO r0 ∗
       apply.ltHalf E L0 ∗ apply.everOwn E U ∗
       -- (in the monotone mode, every id of `U` live: `ever_live_modeM`)
       □ (⌜mono = true → ∀ u ∈ U, u ∈ L0⌝ -∗
         [∗list] x ∈ recs, ⌜x.1 ∉ U⌝ ∨ lease.leaseReqIs (mvccLeases E.γ) x.1 (reqOf x.1)) ∗
       □ ([∗list] id ∈ recs.map (·.1), lease.leaseGranted (mvccLeases E.γ) id) ∗
       lease.lessorInv lp (mvccLeases E.γ) ∗ srvLessorAddr s ↦□ lease.lessorIface lp ∗
       lease.lessorModeIs (mvccLeases E.γ) mono ∗
       -- (2026-11-04, the lease-expiry plan's step 2) the lessor's configuration (`minLeaseTTL`, for
       -- `Recover`'s TTLs)
       lease.lessorCfg lp ∗
       -- (#90 pg66, S8c's (B), ledger pg65 (R1)) the lessor's minimum TTL, the cluster's, and the records' TTLs the
       -- server's TTL pin's (`srvWlt`; `applySnapshot`'s `snap_ttlPin` at the image's log), for `Recover`'s wand
       lease.lF go!"minLeaseTTL" lp ↦□ ρ.kv.lt.mt ∗
       □ (∀ (γl : GName) (id tr : w64), ⌜(id, tr) ∈ recs.map (fun x => (x.1, x.2.1))⌝ -∗
         srvWlt ρ.kv γl id (sint.Z (lease.grantTTL ρ.kv.lt.mt tr))) ∗
       -- (strict M1, 2026-11-06) the KV the store's handle, mvcc's image of the image's model, its
       -- compaction revision's permit (until then the KV's closer, its close right now `mvccOpen E.γ`; the
       -- watchable store, `certOk`, the restored log's receipt, the permits at the records)
       srvKVAddr s ↦□ E.kv ∗
       mvcc.api.mvccImage D (kvModel γr.kv A') (crevOf γr.kv A') u ∗
       E.Cp (crevOf γr.kv A') ∗
       □ (∀ (γB : backend.BNames) (b : Loc), mvcc.keySized γB d.P b) ∗ srvWTPool E γp ∗
       rnStorageAddr (srvRAddr s) ↦□ (interface.mkOk (go.GoType.PointerType
         go_etcd_io.etcd.server.v3.storage.storage.ty) #stp : GoInterface) ∗
       (∃ h : WalH GF, isWalStorage (interface.mkOk (go.GoType.PointerType
         go_etcd_io.etcd.server.v3.storage.storage.ty) #stp) h ss) ∗
       rnSnapInv γw.node γw.id (config.snapDirOf cfg.DataDir') γd img (snapRmM γt) ∗
       srvAlarmStoreAddr s ↦□ al ∗ isAlarmStore al CorruptionCheck.noSpaceOnly ∗
       srvAuthStoreAddr s ↦□ auth.authIface ast ∗ srvClusterAddr s ↦□ cl ∗
       membership.isRaftCluster cl ∗
       -- (premise-fixes-6) the cluster's logger, a zap logger (`RaftCluster.Recover`'s)
       (∃ lgc : Loc, membership.rcLgAddr cl ↦□ lgc ∗ zapLoggerOk lgc) ∗
       -- (recover-proof, 2026-12-04, coordinator-E #50 7424945860) the cluster id, read-only (`Recover`'s
       -- member loop logs it): the apply thread's (`srvApRes`'s `rcCidAddr`)
       (∃ cid : w64, membership.clusterCid cl cid) ∗
       rnTransportAddr (srvRAddr s) ↦□ (interface.mkOk (go.GoType.PointerType
         go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Transport.ty) #t : GoInterface) ∗
       trLive γn t c rs ∗ srvMemberIDAddr s ↦□ idm ∗
       -- (2026-12-11: until then the persistent `srvMembersDir cl ps dir`, false) the image's members the directory's
       ⌜membersDirOk memI ps dir⌝ ∗
       epMemSnapAddr ep ↦ msi ∗ epConfState ep cs0 ∗ (∃ p : Loc, epReplayConfAddr ep ↦ p) ∗
       srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ fg ∗ isFeatureGate fg ∗
       srvCfgFieldAddr s go!"QuotaBackendBytes" ↦□ quota ∗
       srvCfgFieldAddr s go!"WarningApplyDuration" ↦□ wad ∗
       srvStopChans γr.raft.raft.cl γ d TMo ∗ backend.bOpen d.γB (srvOpenQ E.authMode) ∗
       -- (2026-11-02, the backend-auth-split stage) the apply thread's token, for the pooled
       -- readers of the new backend (the alarm store's, the auth store's and the cluster's
       -- `Recover`) and (strict M1) the store's `Restore`, given back
       threadTok ∗
       snapAuthResM E.authMode s ast E.RD γr A' ∗ srvRLogLb γr.raft A' ∗
       -- (J8a-4, 2026-11-01, the user's decision: `notes/decisions.md`, "J8a-4") the meta reads of
       -- a backend the apply thread opens at the protocol's names `π` over an image whose meta keys
       -- are `π.m0`, from its fresh keys and payment rights (until then of any backend at any names
       -- with `π.m0` the snapshot's, false); (D1) `srvMetaSnap γr.raft.raft.cl γ TMn`'s text
       □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
         ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
         backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
         backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
         ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
           backend.isBackend γB P W (batchLockInv (γ.withPh π) (TMn π γB P Ir' Q')) b -∗ metaSlot γB P b -∗
           applyMetaAt (γ.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
             go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) }}
      (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"applySnapshot")) (Val #ep))
        (Val #ap))
    {{ RET #(); snapWalkPost s ep sv γ ci E ρ γr d D A A' x ss (config.backendPathOf cfg.DataDir') hk γt γn t c rs idm lp al ast cl memI
        quota wad Lr recs U reqOf CIP HkS TMn ∗ notifyRcvN γnc 1 ∗ threadTok ∗ epReplayConfAddr ep ↦ (null : Loc) ∗ rnWalTokA γw (srvRAddr s) q ∗
        ciRaftTerm γ.ci rt ∗ (dghostVar E.γcl (DFrac.own (1 : Qp).half.half) (srvClaimM γr A') ∗ E.LE (srvClaimM γr A')) }} := by
  wp_start as ⟨⟨Hclh, Hle⟩, Htag, Hrtm, #HcpI, #HrtC, #Hsrv, #Hsn, #Hsnap, #Hnc, #Hncb, HwT, Hrcv, Hai, Hat, Hdsi, Hlr, Hbr, #Hcfg, #Hcfgl, #Hssf, #Hhkf, #Hiss, Hfile, Hpath, #HdfOff, #Hfg, #Hvoff, #Hbh, Hst, Hab, HKV, HRS, HL0, HEv0, #HRqs, #HGrs, #Hlinv, #Hlpf, #Hlrev, #Hlcfg, #HlMtW, #HWltR, #Hkvf, #Him, HCp, #HkSz, #HWP, #Hstpf, #Hsws, #Hsdinv, #Half, #HisAl, #Haustf, #Hclf, #Hirc, #Hclgz, #Hcidc, #Htrf, Htlive, #Hmidf, %Hmembers, Hmsi, Hcs0, ⟨%boot, Hboot⟩, #Hfgf, #Hfgok, #Hqbf, #Hwadf, #HoSC, HoOh, HthT, HauR, #HA', #HmetaB⟩
  ihave #Hsrv' := Hsrv
  iunfold isServerM at Hsrv'
  icases Hsrv' with ⟨-, -, -, ⟨%sfv, #Hfl⟩, #Hatm, -⟩
  iunfold srvFieldsAtM at Hfl
  icases Hfl with ⟨#Hlgf, #Hlgz, -⟩
  ihave %Hlgnn := zapLoggerOk_ne_null _ $$ Hlgz
  ihave Hinit : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, -, -, -, ⟨%gg, #Hgg, #Hggs⟩, -⟩
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hpbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Hsnap' := Hsnap
  iunfold ownSnapM at Hsnap'
  icases Hsnap' with ⟨%sds, %smp, %suf, %Hsnn, #HsD, #Hsd, #HsM, #Hsm, #Hspb⟩
  ihave #Hrpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
  · iPkgInit
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply hIES sn DFrac.discard (some sv) $$ [$Hrpkg] as %b ⟨%Hb, -⟩
  · simp only [snapOpt]; iexact Hsnap
  simp only [Option.elim] at Hb
  subst Hb
  have hne : sv.Metadata'.Index' ≠ W64 0 := by intro h; rw [h] at hi; word
  simp only [hne, decide_false]
  (try wp_auto)
  iunfold go_etcd_io.etcd.server.v3.storage.mvcc.gaugeSpec at Hggs
  icases Hggs with ⟨#HInc, #HDec, -⟩
  wp_apply HInc
  (try wp_auto)
  wp_apply hLg s sfv.lg $$ [Hlr] as ⟨-, Hlr⟩
  · iframe #; iframe Hlr
  (try wp_auto)
  -- the "applying snapshot" log
  wp_apply hU64 as %fl1 -
  wp_apply hU64 as %fl2 -
  wp_apply hGI $$ [Hsm] as -
  · iframe #
  wp_apply hU64 as %fl3 -
  wp_apply hGT $$ [Hsm] as -
  · iframe #
  wp_apply hU64 as %fl4 -
  wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [fl1, fl2, fl3, fl4]
  isplitr
  · ipureintro; rfl
  iintro %fsl1 ⟨-, -⟩
  (try wp_auto)
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  -- `if GetIndex() <= ep.appliedi { Panic }`: not taken
  wp_apply hGI $$ [Hsm] as -
  · iframe #
  (try wp_auto)
  wp_if_destruct
  · exfalso; word
  (try wp_auto)
  -- `<-toApply.notifyc`: raft persisted the snapshot
  wp_apply wp_notify2_receive1 γnc nc (rnSnapSent1 γw.wal γw.walK.γc sv.Metadata'.Index')
      iprop(True) $$ [Hrcv] as ⟨Hrcv, #HS1⟩
  · iframe #; iexact Hrcv
  iunfold rnSnapSent1 at HS1
  icases HS1 with ⟨⟨%iw, %mw, #Hwrec, %Hmw⟩, -⟩
  (try wp_auto)
  ihave #HsrvCI := Hsrv
  iunfold isServerM at HsrvCI
  icases HsrvCI with ⟨-, #HCI, -, -⟩
  iunfold isServerCI at HCI
  icases HCI with ⟨#Hcif, #Hisci, #Hinv, #Hend⟩
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  -- `s.bemu.Lock()`: `bemu`'s whole lock invariant
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold srvBemuReaderAt at Hbr
  wp_apply sync.RWMutex.wp_Lock $$ [$Hbr] as ⟨Hbl, Hbm⟩
  (try wp_auto)
  -- `OpenSnapshotBackend(s.Cfg, s.snapshotter, snapshot, s.beHooks)`: the snapshot's backend, its
  -- names announced (`snap_create`), the store's late registration slot fresh
  -- (strict M1) the store's registration and the write invariant the backend is opened at
  imod hWA with ⟨%gx', HwReg, HlateW⟩
  imod (ghostVar_alloc (GF := GF) sv.Metadata'.Index') with ⟨%γmt0, Hmt0⟩
  icases ghostVar_halves γmt0 _ $$ Hmt0 with ⟨Hmt0a, Hmt0b⟩
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γwr0, Hwr0⟩
  -- (I-L, the fold) the new backend's counter at its opened stored index (the snapshot's); the batch lock's half is
  -- dropped
  imod (lsOwn_alloc (GF := GF) (uint.nat sv.Metadata'.Index')) with ⟨%γls0, Hls0, -⟩
  -- (I-L, backend-il lead 13) the lock generation's floor at the opened stored index
  imod (srvLockQ_alloc (GF := GF) sv.Metadata'.Index') with ⟨%γq0, Hq0, -⟩
  imod (token_alloc (GF := GF)) with ⟨%γpd0, Hpd0⟩
  -- (claim tie step 4) the new backend's claim ghost, at the image's claim
  imod (dghostVar_alloc (GF := GF) (claimOfP d.P D)) with ⟨%γck0, Hck0⟩
  let π0 : ApplyPhys := ⟨γmt0, γwr0, γpd0, (sv.Metadata'.Index', tI), γmt0, γmt0, γmt0, metaRaftTermOf D, γck0, γls0, γq0, γmt0, default, (d.BT, d.hookMax, d.limit), γ.ci.rs⟩
  -- (keepfix (c) S5) the image's stored pair, committed (the reload's and the new lock's row)
  ihave #HpairI : iprop(⌜π0.m0.1 = W64 0⌝ ∨ □ srvCIPair γr.raft.raft.cl π0.m0.1 π0.m0.2) $$ []
  · iright; iexact HcpI
  -- (D1 (d)) at the new generation's lock data `TMn` (`snapCreateLaw`; default `snap_create`'s)
  ihave Hcreate := hCr γ π0 d.P D (mvcc.api.mvccW gx') (srvLink γr.raft.raft ρ.lw) hmeta rfl hP.2.2.1 rfl
    $$ HmetaB HpairI Hinv Hpd0 Hmt0a Hck0 HlateW [] [] Hq0
  · iintro %_; itrivial
  · iintro %_; itrivial
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #HtpS := isServerM_termPos srvTermPos_of_cluster_holds s γ ci TM E ρ γr (CIP := CIP) (HkS := HkS) (TMs := TMo) $$ Hsrv
  -- (D1 (e)) the hooks' contract at `CIP`, `TMn` (`snapHooksLaw`; default `hooksOk_server_fut`)
  ihave #Hhooks := hHks hOn hSave hPut hBUR hID hName hSafe γ π0 ci d.P
    (fun _ => mvcc.api.mvccW gx') hk lgh hP.2.2.1 hP.2.2.2 (srvLink γr.raft.raft ρ.lw) $$ [$Hspkg $Hbpkg $Hschpkg $Hcipkg $Hbh $Hisci $HtpS $Hinv]
  -- (2026-11-06, `notes/begin-tok-plan.md`) `OpenSnapshotBackend`'s instance, from the server's bound
  ihave %Htb0 : ⌜threadBound GF ≤ backend.rdPoolN⌝ $$ [Hsrv]
  · iunfold isServerM at Hsrv
    icases Hsrv with ⟨-, -, -, -, -, -, -, %h, -⟩
    ipureintro; exact h
  haveI : ThreadBoundLe GF (2 ^ 29) := ⟨by unfold backend.rdPoolN at Htb0; omega⟩
  -- (#30, 2026-11-22) and its receipt bound, `backend.New`'s
  haveI : ReceiptBoundLe GF (2 ^ 60) := ⟨hrbw⟩
  -- (bootstrap restart S4-A) the metadata at its wire content, `OpenSnapshotBackend`'s
  ihave ⟨%smo, #Hsmo, %hsmo⟩ := smOpt_smOptCC smp DFrac.discard sv.Metadata' $$ Hsm
  wp_apply storage.OpenSnapshotBackend.spec_plain hOSB cfg ss sn smp hk DFrac.discard DFrac.discard sv.Metadata' smo d.P D
      (fun _ => mvcc.api.mvccW gx') (fun γB => batchLockInv (γ.withPh (futPhys π0 γB)) (TMn (futPhys π0 γB) γB d.P iprop(True) (fun _ => iprop(True))))
      (snapOpenKR_TM TMn γ π0 d.P D (fun _ => iprop(True)) (fun _ _ => iprop(True)) (fun _ _ => iprop(True))) d.γB.db (monoNatAuthOwn γt 1 nt) hdd hsmo.1 $$ [Hfile Hpath Hcreate]
    as %be %err ⟨-, -, Hres⟩
  · iframe #; iframe Hfile Hpath
    iunfold storage.openPre
    iframe Hfg Hhooks Hvoff Hcfgl
    isplitr
    · ipureintro; exact ⟨hdbo, hmmap, KBReal_WfAt d hP.1 hmeta hcl.2, hP.2.1, hdd⟩
    iapply storage.freshK_plain $$ Hcreate
  icases Hres with (⟨%Herr, %nb, %γB, %Hbe, Hnew, #HhkAt, Hdbp, Hγt, #HnFile, -⟩ | ⟨%Herr, -, -⟩)
  rotate_left
  · exfalso
    exact Herr.2.2 ⟨hsop.1 ss, hsop.2.1 _ _⟩
  subst Herr Hbe
  -- (2026-11-02, the backend-auth-split stage) the new backend's reader slots into its pool and the
  -- counted stock (`backend.newPostK_pool`), within the server's thread bound (`isServer`'s)
  ihave %Hrdb : ⌜threadBound GF ≤ backend.rdPoolN⌝ $$ [Hsrv]
  · iunfold isServerM at Hsrv
    icases Hsrv with ⟨-, -, -, -, -, -, -, %h, -⟩
    ipureintro; exact h
  -- (2026-11-29, the meta-read fix) the pool from `rdPoolN - 1` of them, one spare: the apply
  -- thread's meta reader's slot of the new backend
  imod backend.newPostK_poolM Hrdb ⊤ _ _ _ _ _ _ _ $$ Hnew with ⟨Hnew, HnTok, HnRX, HnOk⟩
  -- (claim tie step 4, G1(a) part 2) the client's half of the new backend's open-value keys' flag at `0`, with the
  -- open's record: lent to the loader's reader, then the apply thread's (`snapWalkPost`)
  iunfold backend.okCl at HnOk
  icases HnOk with ⟨HokO, #HokP⟩
  -- (strict M1) the new backend's instance, compacting (the API's storage), at the old one's
  -- parameters
  obtain ⟨d', hγ', hbe', hgx', hP', hcm'⟩ : ∃ d' : mvcc.KBReal, d'.γB = γB ∧ d'.be = nb ∧
      d'.gx = gx' ∧ d'.P = d.P ∧ d'.cm = true :=
    ⟨{ d with γB := γB, be := nb, gx := gx', cm := true }, rfl, rfl, rfl, rfl, rfl⟩
  subst hγ' hbe' hgx'
  have hbr' : mvcc.bridgeParams d'.P := by rw [hP']; exact hbr
  -- the opener's `K` (the announcement's pieces) out of the post; the rest is the store's, at
  -- `K := True` (`etcdStorage_open.law`'s `newPostKP`)
  iunfold backend.newPostKP at Hnew
  icases Hnew with ⟨#HnBS, #HnSC, HnK, HnV, HnH, HnRB, #HnPool, HnRT, HnDl, HnFk, HnSr⟩
  ihave #HnB := backend.isBackendS_isBackend _ _ _ _ _ _ _ $$ HnBS
  -- (the backend-model predicate stage, part 2) the new backend's hook values' bit, `true`: the
  -- snapshot's data holds the protocol's meta keys (`hmeta`)
  icases HnSr with ⟨HnFc, HnSr⟩
  icases backend.fkCl_hvV_keep _ _ _ $$ HnFc with ⟨HnFc, #Hhv0⟩
  ihave Hnew : backend.newPostKP (GF := GF) d'.γB d.P (fun _ => mvcc.api.mvccW d'.gx)
      (fun γB => batchLockInv (γ.withPh (futPhys π0 γB)) (TMn (futPhys π0 γB) γB d.P iprop(True) (fun _ => iprop(True)))) (fun _ => iprop(True))
      d'.be D $$ [HnV HnH HnRB HnRT HnDl HnFk HnFc HnSr]
  · iunfold backend.newPostKP
    iframe HnBS HnSC HnV HnH HnRB HnPool HnRT HnDl HnFk HnFc HnSr
  ihave #HhkAtN : backend.hooksAt d'.be (storage.hooksIface hk) $$ []
  · iexact HhkAt
  iunfold snapOpenKR_TM at HnK
  icases HnK with ⟨HnCls, HnCk, HmetaN, %jf, %γcf, Htcf, #Hidxf⟩
  -- (2026-12-14, #92 7705547907) the new backend's claim-ghost half: the thread's `⅜`, and the writer link's claim slot's
  -- `⅛` (`HnSl`, at the relink)
  ihave ⟨HnCk, HnSl⟩ := apply.ckHalf_split π0.ck _ $$ HnCk
  (try wp_auto)
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  -- `s.consistIndex.SetBackend(newbe)`: the protocol moves to the snapshot's backend's names
  iunfold applyBackend at Hab
  icases Hab with ⟨Hown, Hmo⟩
  ihave #Hcipkg' : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  let π' := futPhys π0 d'.γB
  ihave Hls' : lsOwn (GF := GF) π' $$ [Hls0]
  · iunfold lsOwn; iexact Hls0
  let s' : ApplyState := ⟨W64 0, sv.Metadata'.Index', sv.Metadata'.Index', false⟩
  -- (d6 round (B) B2, gap (ii)) the apply thread's KV resources and the old backend's share split before the swap: the swap
  -- lends the link with the thread's lend halves (`srvLink_lendU`), which come back at the restore's relink
  ihave HKV := (srvApplyKVM_open _ _ _ _ _).1 $$ HKV
  icases HKV with ⟨%ua, Hua, #Hufor, HaKV, Hbo, Hrev, Hauar, ⟨%w0, %RD0, #Hwf, #Hwok, HRD0⟩, Hrdat⟩
  icases srvBeOwn_share s E $$ Hbo with ⟨Hbo, %dS, %hdS, #HshO, HrQ⟩
  have hdS : dS = d := srvBkTie_inj dS d (hdS.symm.trans hkb)
  subst dS
  icases srvBeOwnLent_lend s E ρ.lw $$ Hbo with ⟨Hlh, Hub, Hbo⟩
  wp_apply (wp_ci_swapRL hSB γ ci st s' π' jf γcf b _ rt rfl rfl
      ⟨by simp [s', ciEff, π', π0], by simp [s', ciEff, π', π0]⟩ (by simpa [π', π0] using hle)
      (srvLink γr.raft.raft ρ.lw)
      iprop(unbumpWit ρ.lw ∗ ∃ (nm : SrvLate) (v : mvcc.Log × Option (List mvcc.Change)),
        ghostVar nm.γs.st (1 : Qp).half.half.half v ∗ lentOut ρ.lw nm (uint.nat st.p) ∗
        -- (2026-12-14) the OLD backend's claim slot, dropped (its ghost is retired with the old backend)
        lpSlotN γr.raft.raft nm γ.ph st))
    $$ [Hst Hown Hmt0b Hwr0 Hls' Htcf Hrtm Hlh Hub] as ⟨Hst, #Hreg', Hfs, Hown, Hrtm, Hub, %nmL, %vL, HvL, HoL, -⟩
  · iframe #; iframe Hst Hown Hmt0b Hwr0 Hls' Htcf Hrtm
    iintro Hls HL
    imod srvLink_lendU γ γr.raft.raft ρ.lw π' st s' rfl $$ [$Hlh $Hub $Hls $HL] with ⟨Hub, HL, HX⟩
    imodintro
    iframe HL Hub HX
  -- the new backend's payment rights, back from the futures: its write-back tokens, its open
  -- token (the constructors' half, the pool's shares, the counted stock's shares)
  iunfold futStash at Hfs
  icases Hfs with ⟨Hnwb, Hnop⟩
  ihave Hnop1 : backend.bOpen (GF := GF) d'.γB 1 $$ [Hnop HnCls]
  · iunfold backend.bOpen; iframe Hnop HnCls
  icases (backend.bOpen_one_pool d'.γB).1 $$ Hnop1 with ⟨HnOh, HnOp, HnOs⟩
  ihave ⟨HnPl, HnOX, HnOB⟩ := backend.bkRPool_intro d'.γB d.P d'.be $$ [$HnPool $HnOp]
  -- (strict M1) the counted stock's open shares: the store's `rdStockN - 2`, and two for the
  -- server's long-lived readers (the apply thread's, the storage-version monitor's)
  icases (rdStock_split2 (backend.bOpen (GF := GF) d'.γB backend.rdOpen)).1 $$ HnOs
    with ⟨HnOs, HnOa, HnOm⟩
  -- the write-back tokens: two for the lessor's `Recover`, one for the hook's install, two for the
  -- alarm store's and the cluster's `Recover` and (prove-ps2-v3alarm, 2026-11-24: `restore`'s
  -- `ForceCommit`) one more for the alarm store's, two for the store; the rest the new backend's stock
  ihave Hnwb : ownToks d'.γB.wb ((backend.wbInit - 2) + 2) $$ [Hnwb]
  · rw [show (backend.wbInit - 2) + 2 = backend.wbInit by unfold backend.wbInit; omega]
    iexact Hnwb
  icases ownToks_add_1 2 _ d'.γB.wb $$ Hnwb with ⟨Hnwb, Hwb2⟩
  icases toks_take d'.γB.wb _ 1 (by unfold backend.wbInit; omega) $$ Hnwb with ⟨Hnwb, Hwb1⟩
  icases toks_take d'.γB.wb _ 2 (by unfold backend.wbInit; omega) $$ Hnwb with ⟨Hnwb, Hwb2'⟩
  icases toks_take d'.γB.wb _ 1 (by unfold backend.wbInit; omega) $$ Hnwb with ⟨Hnwb, Hws1⟩
  icases toks_take d'.γB.wb _ 1 (by unfold backend.wbInit; omega) $$ Hnwb with ⟨Hnwb, Hws2⟩
  icases toks_take d'.γB.wb _ 1 (by unfold backend.wbInit; omega) $$ Hnwb with ⟨Hnwb, Hwa2⟩
  imod srvWTStock_alloc γp.cnt d' (backend.wbInit - 2 - 1 - 2 - 1 - 1 - 1) (by unfold backend.wbInit; omega) ⊤ $$ [Hnwb] with #HnS
  · iexact Hnwb
  ihave #HnSup := wbSupply_of_stock E γp d' $$ [$HWP $HnS]
  -- (strict M1) the store's resources over the new backend (`etcdStorage_open.law`), at the
  -- image's committed log `A'`, and the client's rest (`backendRest_open.law`), with two counted
  -- slots for the server's readers
  ihave #HkSz' : □ (∀ (γ' : backend.BNames) (b' : Loc), mvcc.keySized (GF := GF) γ' d'.P b') $$ []
  · rw [hP']; iexact HkSz
  imod (hOpen d' (fun γB => batchLockInv (γ.withPh (futPhys π0 γB)) (TMn (futPhys π0 γB) γB d.P iprop(True) (fun _ => iprop(True))))
      (fun _ => iprop(True)) D (kvModel γr.kv A') (crevOf γr.kv A') u hbr' (by rw [hP']; exact hlpw) hcm')
    $$ [Hnew Hws1 Hws2 HwReg HnOs] with ⟨HsF, Hrest, Hrt1, Hrt2⟩
  · rw [hP']
    iframe HkSz Him Hnew HwReg HnOs HnSup
    iunfold backend.wbTok
    iframe Hws1 Hws2
  dsimp only at *
  ihave ⟨#HnSC', -, HnH, HnRB, #HnPool', HnRA⟩ := hRest d'.γB d'.P (fun _ => iprop(True)) d'.be D $$ Hrest
  ihave HrtA : apply.bkRT (GF := GF) d' $$ [Hrt1 HnOa]
  · iunfold apply.bkRT; iframe Hrt1 HnOa
  ihave HrtM : apply.bkRT (GF := GF) d' $$ [Hrt2 HnOm]
  · iunfold apply.bkRT; iframe Hrt2 HnOm
  -- the old backend's objects, from the rest resource
  -- (the lease-grant stage, 2.9; the lease-expiry plan's X2) a cluster that grants none
  obtain ⟨secured, hRO, -⟩ := hRO
  rw [hRO]
  iunfold srvRestOwnAtH at HRS
  icases HRS with ⟨HoRO, HoObj⟩
  iunfold srvRestOwnAt at HoRO
  -- (P6.2) the old backend's buckets: nothing uses them after the install
  icases HoRO with ⟨-, -, ⟨HoMem, HoVt⟩, -⟩
  iunfold srvObjsOn at HoObj
  icases HoObj with ⟨HoAl, HoAu, HoLe, HoCl⟩
  -- the apply thread's KV resources (P6.2: by the mode, `srvApplyKVM_open`); (the lease-expiry
  -- plan's step 2) the lessor's range deleter, `Hrdat`
  -- (the mvcc merge) the row by the mode (`srvApplyKVM_open`)
  ihave #Haus := applierFor_envAus ua E $$ Hufor
  -- (auth-lease S4 item 7b F4) the lessor window freed (the tie's free marker, outside the no-snapshot mode),
  -- the applier state at the server's environment, which has no window (`srvEnvOk`)
  ihave #HsrvF := Hsrv
  iunfold isServerM at HsrvF
  icases HsrvF with ⟨-, -, -, ⟨%vF, HfF⟩, #HatF, -⟩
  iunfold srvFieldsAtM at HfF
  icases HfF with ⟨-, -, -, -, -, %HenvF, -⟩
  iunfold srvAtomicsM at HatF
  icases HatF with ⟨-, -, #HkviF⟩
  ihave ⟨#HwTie, %HwOkF⟩ := srvKVInvsM_winTie s E γr $$ HkviF
  have hwin0 : E.win = none := HenvF.2.2.1.1
  have hEw : ({ E with win := none } : apply.AEnv GF) = E := by rw [← hwin0]
  iunfold srvApplyKVW at HaKV
  icases HaKV with ⟨%wn, -, HaKV⟩
  imod (haveI := HwOkF.1; haveI := HwOkF.2.1;
    srvApi.applyKV_free E _ (fun h => absurd h hns) wn ua x) $$ [HwTie HaKV] with HaKV
  · iframe HwTie HaKV
  ihave HaKV : apply.applyKV E (srvApi.srvChan γ ρ.lw) ua x $$ [HaKV]
  · iExactEq HaKV; rw [hEw]
  iunfold apply.applyKV at HaKV
  icases HaKV with ⟨%up, %Hup, HuOwn, HkvOwn, HcO⟩
  iunfold apply.cmpOwn at HcO
  icases HcO with ⟨HmO, HcrO⟩
  iunfold apply.kvOwn at HkvOwn
  icases HkvOwn with ⟨⟨%c0, HwSt⟩, HkBk, HlLive, HERD⟩
  iunfold apply.kvBk at HkBk
  icases HkBk with ⟨%B0, HmB, Htk, -, HB0⟩
  rw [hkb]
  iunfold srvBkTie at HB0
  icases HB0 with %HB0
  subst B0
  -- (B3, d6 §13.12.1) `Restore` takes the old backend's whole share: its share invariant's half, lent for good (G2)
  -- (d6 step a2) with the row's quarter, taken out of the apply thread's part of `s.be`
  imod srvShare_lend hj E.γ d E.γl (E.Pk d) $$ HshO HmB HrQ Htk with HmB
  ihave HwSt' := HwSt
  iunfold srvApi.wStQ at HwSt'
  icases HwSt' with ⟨HwSt1, HwSt2⟩
  -- (live289) the ordinary channel's right is the quarter: `cmpRight (srvChan …).loan` is `crOwn`
  ihave HcrO : ghostVar E.γs.cr (1 : Qp).half.half x.crev $$ [HcrO]
  · iExactEq HcrO; unfold apply.cmpRight apply.cmpShare srvApi.srvChan; rfl
  icombine HwSt2 HcrO gives %Hc0
  obtain ⟨-, Hc0⟩ := Hc0
  subst Hc0
  ihave HwSt : srvApi.wStQ (GF := GF) E.γs E.stq x.log x.crev $$ [HwSt1 HwSt2]
  · iunfold srvApi.wStQ; iframe HwSt1 HwSt2
  ihave HcrO : srvApi.crOwn (GF := GF) E.γs x.crev $$ [HcrO]
  · iunfold srvApi.crOwn; iexact HcrO
  -- (auth-lease S4 item 7b) no lessor window at the server's environment (`srvEnvOk`)
  ihave #HsrvW := Hsrv
  iunfold isServerM at HsrvW
  icases HsrvW with ⟨-, -, -, ⟨%vW, HfW⟩, -⟩
  iunfold srvFieldsAtM at HfW
  icases HfW with ⟨-, -, -, -, -, %HenvW, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HbhW, -⟩
  ihave %hPrW := srvBeHooked_prB $$ HbhW
  have hwin : E.win = none := HenvW.2.2.1.1
  iunfold apply.leasesLive at HlLive
  icases HlLive with ⟨%Ll, #HlK, HlUser, HlLt, HlWt⟩
  rw [hwin]
  -- (S2–S4, Probe 4) the two halves of the live set agree, and move to the records' ids
  iunfold apply.liveHalf at HlLt
  icases HlLt with ⟨HlLt, Hdom⟩
  imod ltHalf_agree_upd E Ll L0 Lr $$ HlLt HL0 with ⟨%HLeq, HLt1, HLt2⟩
  iunfold lease.lessorUserW at HlUser
  icases HlUser with ⟨HlOwn, HlRd, HlRv⟩
  -- The ordinary restore call uses the uninstalled backend's domain right.
  have hrow : E.lpRow = none := (HenvW.2.2.1.2.2.2.1.1 hPrW).1
  -- the store invariant and the store's handle (`isServer`'s `srvKVInvsOff`)
  ihave #Hsrv3 := Hsrv
  iunfold isServerM at Hsrv3
  icases Hsrv3 with ⟨-, -, -, -, #Hat3, -⟩
  iunfold srvAtomicsM at Hat3
  icases Hat3 with ⟨-, -, #Hkvi⟩
  ihave ⟨#HkS, %Hkm⟩ := srvKVInvsM_kvStoreInvW s E γr $$ Hkvi
  rw [Hkm.1, Hkm.2]
  ihave #HkS' := HkS
  iunfold srvApi.kvStoreInvG at HkS'
  icases HkS' with ⟨#HisM, -⟩
  (try wp_auto)
  -- "restoring lease store", then (lease-fix7) the demotion, (lease-fix6) the claim loaded, then
  -- `s.lessor.Recover(newbe, …)`
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  -- (lease timing S5 stage B, 2026-12-06) `s.loadLeaseClaim(newbe)` (lease-fix6, 2026-12-08: before the lessor's `Recover`, which it
  -- followed until then): the claim the new backend holds
  -- its read through the new backend's shared read transaction (`bk_metaReadTxAnyX`), on the meta
  -- reader's token (`HrtM`, lent and given back); the claim fields and the lessor from the server's
  ihave #HbkpkgC : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #HschpkgC : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #HnBC : backend.isBackend (GF := GF) d'.γB d'.P (mvcc.api.mvccW d'.gx)
      (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True)))) d'.be $$ []
  · rw [hP']; iexact HnB
  ihave #HhvC : backend.hvV (GF := GF) d'.γB true $$ []
  · iExactEq Hhv0; rw [backend.hvWInit_of_wf (KBReal_hvWfD_of_metaIs d hmeta hcl.2)]
  have hciC : ciKeys d'.P := by rw [hP']; exact hP.2.2.1
  ihave #HsrvC := Hsrv
  iunfold isServerM at HsrvC
  icases HsrvC with ⟨-, -, -, ⟨%vC, HfC⟩, -, -⟩
  iunfold srvFieldsAtM at HfC
  icases HfC with ⟨-, -, -, -, -, -, -, #HlvC, #HlokC, -, -, -, -, -, -, -, -, -, -, -, -, -, #HlciC⟩
  ihave %HlvEq := typedPointsto_agree_wand _ _ _ _ _ $$ HlvC Hlpf
  ihave #HlokL : lessorOk (GF := GF) ρ.kv E.lg ρ.kv.au (lease.lessorIface lp) $$ []
  · first | (rw [← HlvEq]; iexact HlokC) | (rw [HlvEq]; iexact HlokC)
  iclear HlvC
  iclear HlokC
  -- (lease-fix7, 2026-12-08) `s.leaseDemote()`: every restore demotes the lessor first (its claim `0`), then
  -- loads the image's claim
  -- (#90 r36, ledger 2026-12-09 r36) with the apply thread's half of the lessor's epoch (`E.LE`, the server's
  -- `srvLessorEpoch`, `srvEnvOk`'s `srvLpFix`), lent: the epoch ends (`epochEnded`), what `Recover` takes
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hfixE⟩ := HenvW.2.2.2
  ihave Hle : srvLessorEpochAt (GF := GF) (srvRowOf E.lpRow) s ρ.kv (mvcc.api.mvccLeases E.γ) cw $$ [Hle]
  · rw [← hfixE.le]; iexact Hle
  iunfold srvLessorEpochAt at Hle
  icases Hle with ⟨%lE, %εE, #HlE, HepE, #HpoolE, %HεE, HrvE⟩
  ihave %HlEq := typedPointsto_agree_wand _ _ _ _ _ $$ HlE Hlpf
  subst HlEq
  ihave HepE : lessorEpochO ρ.kv (lease.lessorIface lp) (some (mvcc.api.mvccLeases E.γ, εE)) $$ [HepE]
  · iExactEq HepE; rfl
  wp_apply (hLD s ρ.kv E.γcl E.lg ρ.kv.au (lease.lessorIface lp) (some (mvcc.api.mvccLeases E.γ, εE))) $$ [HepE]
    as ⟨HepE, HendE⟩
  · iframe HlciC Hlpf HlokL HepE
  ihave #HeeE : lease.epochEnded (GF := GF) (mvcc.api.mvccLeases E.γ) εE $$ [HendE]
  · iapply HendE; ipureintro; rfl
  ihave HepE : lessorEpoch (GF := GF) ρ.kv (lease.lessorIface lp) (mvcc.api.mvccLeases E.γ) εE $$ [HepE]
  · iExactEq HepE; rfl
  iunfold lessorEpoch at HepE
  icases HepE with ⟨%lpE, %HlpE, #HinvE, HehE, #HpinsE⟩
  (try wp_auto)
  -- (the claim tie's ghost) the claim loaded is the claim of the image's log `A'` (its stored index, `hmeta`, `hiA`)
  ihave #HokPC : backend.okOpen (GF := GF) d'.γB 0 (backend.okData d'.P D) $$ []
  · rw [hP']; iexact HokP
  -- (#90 r47, ledger 2026-12-09 r47) the claim only moves forward: the image's claim is at least the apply thread's
  -- (`cw`, the claim of the applied log `A`, a prefix of the image's `A'`: the snapshot's index is at least the applied
  -- one, and the claim grows along the log without wrapping), so the epoch, at most `cw`, is at most the image's claim.
  -- (#90 r48) `cw = srvClaimM γr A` (`hcwA`), `A <+: A'` (`hAA'`), `A'` shorter than `2^64` (`hiA`):
  -- `kvClaim_mono_prefix`.
  have hcw : uint.nat cw ≤ uint.nat (srvClaimM γr A') := by
    have hlen : A'.length < 2 ^ 64 := by
      have hb : uint.Z sv.Metadata'.Index' < 2 ^ 64 := by word
      have h0 : 0 ≤ uint.Z γr.raft.ai0 := by word
      omega
    have := kvClaim_mono_prefix γr.kv A A' hAA' hlen
    rw [hcwA]; unfold srvClaimM; word
  -- (#90 S7b, pg36, ledger 2026-12-11 pg35 (B)) the install's case of `loadLeaseClaim`: the thread's `¼`, T3′'s floor
  -- raised inside the applied index's invariant (the server's, `srvAtomicsM`) to the image's claim, at least `cw`
  ihave #HsrvA := Hsrv
  iunfold isServerM at HsrvA
  icases HsrvA with ⟨-, -, -, -, #HatA, -⟩
  iunfold srvAtomicsM at HatA
  icases HatA with ⟨#HainvW, -, -⟩
  ihave #HpLLC : ⌜E.γcl = E.γcl ∧ uint.Z cw ≤ uint.Z (srvClaimM γr A')⌝ $$ []
  · ipureintro; exact ⟨rfl, by word⟩
  wp_apply (hLLC (some E) s _ E.γcl _ _ _ _ iprop(mvcc.bkRTx d'.γB d'.P d'.be ∗ backend.okOwn d'.γB 0) _ γr A'
      (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) hcl.1)
      $$ [HrtM HokO Hclh] as ⟨⟨HrtM, HokO⟩, Hclh⟩
  · dsimp only
    iframe HlciC Hlpf HlokL Hclh HainvW HpLLC
    isplitl [HrtM HokO]
    · iframe HokO; iunfold mvcc.bkRTx; iunfold apply.bkRT at HrtM; iExactEq HrtM; rfl
    iintro !> %Φ' !> - HΦ'
    wp_apply (hRTx d'.γB d'.P _ _ (fun _ => iprop(True)) d'.be) $$ [$HnBC] as %rt #Hrtf
    iapply HΦ'
    iapply (bk_claimReadTxV hrRL hrRU hrUR hID hName hSafe d' hciC _ _ d'.be rt D)
    iframe HbkpkgC HschpkgC HnBC Hrtf HokPC
  ihave Hclh : dghostVar (GF := GF) E.γcl (DFrac.own (1 : Qp).half.half) (srvClaimM γr A') $$ [Hclh]
  · iexact Hclh
  ihave HrtM : apply.bkRT (GF := GF) d' $$ [HrtM]
  · iunfold apply.bkRT; iunfold mvcc.bkRTx at HrtM; iExactEq HrtM; rfl
  (try wp_auto)
  -- `s.lessor.Recover(newbe, …)`: the lessor on the new backend, no lease live
  ihave #Hlspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  -- (the lease-expiry plan's S1) the range deleter's owner's half, for `Recover` to replace
  -- (the mvcc merge) `Hrdat` is `∃ rd, lease.rdOwn (mvccLeases E.γ) rd ∗ mvccDeleter rd E.γ`
  icases Hrdat with ⟨%rd0, Hro, -⟩
  have hmonoL : mono = true → ∀ id ∈ Ll, id ∈ recs.map (·.1) := by
    intro hm
    cases hl : E.lg
    · rw [(hlgf hl).2] at hm; cases hm
    · rw [HLeq hl]; exact hrmono hm
  imod ever_live_modeM E lp mono U Ll _ hmlg $$ [Hlinv Hlrev HEv0 HlOwn] with ⟨HEv0, HlOwn, %HUm⟩
  · iframe Hlinv Hlrev HEv0 HlOwn
  have hUL0 : mono = true → ∀ u ∈ U, u ∈ L0 := fun hm u hu => by
    rw [← HLeq (hmlg hm)]; exact HUm hm u hu
  ihave #HRqs := HRqs $$ %hUL0
  have hULL : ∀ id ∈ recs.map (·.1), id ∈ U → id ∈ Ll := by
    intro id hid hu
    cases hm : mono
    · cases hl : E.lg
      · rw [(hlgf hl).1] at hid; cases hid
      · rw [HLeq hl]; exact hrUL hm id hid hu
    · exact HUm hm id hu
  -- the ids the lessor ever had: handed over with a record (in a cluster that grants leases), kept
  -- otherwise
  ihave ⟨HEvR, HEvK⟩ : iprop((if recs = [] then iprop(True) else lease.leaseEver (mvccLeases E.γ) U) ∗
      (if recs = [] then apply.everOwn E U else iprop(True))) $$ [HEv0]
  · by_cases hrn : recs = []
    · rw [if_pos hrn, if_pos hrn]; iframe HEv0
    · rw [if_neg hrn, if_neg hrn]
      cases hl : E.lg
      · exact absurd (hlgf hl).1 hrn
      · isplitl
        · iapply apply.everOwn_of_lg E U hl $$ HEv0
        · itrivial
  -- (#90 pg66, S8c's (B), ledger pg65 (R1)) the records' TTL records, from the server's TTL pin (`srvWPins`'s) and
  -- `srvWlt` of each record at the cluster's minimum, the lessor's cell's
  ihave #HpinsE2 := HpinsE
  icases HpinsE2 with ⟨-, #HtpE, -⟩
  ihave #HTtlR : □ (∀ (id tr : w64), ⌜(id, tr) ∈ recs.map (fun x => (x.1, x.2.1))⌝ -∗ ∀ mt : w64,
      lease.lF go!"minLeaseTTL" lp ↦□ mt -∗
      lease.ttlRec (mvccLeases E.γ) id (sint.Z (lease.grantTTL mt tr))) $$ []
  · iintro !> %id %tr %hm %mt #Hc
    ihave %Hmt := typedPointsto_agree_wand _ _ _ _ _ $$ Hc HlMtW
    subst Hmt
    iapply lease.ttlRec_of_pin (mvccLeases E.γ) (srvWlt ρ.kv)
    isplitl []
    · iexact HtpE
    · imodintro; iapply HWltR $$ %(mvccLeases E.γ) %id %tr %hm
  ihave HU0 := backend.rbUpdS_true (GF := GF) (fun _ => True) (backend.rbData d.P D)
    ((backend.rbData d.P D).insert go!"lease" (((backend.rbData d.P D).lookup go!"lease").getD ∅))
  have htagT : E.lpRow ≠ none ∨ E.lm = .revocable →
      ∀ id, id ∈ (appliedTableM γr A').ids ↔ id ∈ Lr := by
    intro h
    exact ht (apply.AEnv.lg_true_of_lm (by rw [h.resolve_left (fun hn => hn hrow)]; decide))
  icases srvTag_replace E γr A A' Ll Lr hAA' htagT $$ [Htag HA' Hdom HlRv] with ⟨%Dtag,HlRv,HbackTag⟩
  · iframe Htag HA' Hdom HlRv
  wp_apply hLR Dtag lp (mvccLeases E.γ) d.be d' (mvcc.api.mvccW d'.gx)
      (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True)))) (1 : Qp).half
      (fun _ => True) (backend.rbData d.P D) _ rd0 Ll _ mono recs U reqOf Lr εE (fun _ => iprop(True))
      trivial (by rw [hP']; exact hlpw) hbe0 hmonoL hULL hreq hperm hrem hcap
    $$ [$HU0 HoLe HlOwn HlRv HnOh Hwb2 HnRB Hro HEvR HehE]
    as ⟨HnLe, HlOwn, HEvP, #HRq', HlRv, Hro, HnOh, HehE, HnRB, -⟩
  · -- (2026-11-02, the backend-auth-split stage) at every bucket (`rbOwn` is `rbPart ⊤`): the
    -- lessor, first on the new backend, gives its tracked buckets idle (`rbOwnIn ⊤`)
    iunfold backend.rbOwn at HnRB
    rw [hP']; iframe #; iframe HoLe HlOwn HlRv HnOh Hwb2 HnRB Hro HEvR HehE
  ihave ⟨HlRv,Hdom,Htag⟩ := HbackTag $$ HlRv
  ihave HlRv : lease.leaseHandles (mvccLeases E.γ) Lr ∗ apply.domainGateAt E Lr ∗
      ⌜apply.rawDomain E⌝ $$ [HlRv Hdom]
  · iframe HlRv Hdom; ipureintro; exact Or.inl hrow
  -- (#90 r36) the epoch half back into `E.LE`
  ihave Hle : E.LE (srvClaimM γr A') $$ [HehE HrvE]
  · rw [hfixE.le]
    iunfold srvLessorEpochAt
    iexists lease.lessorIface lp, εE
    iframe Hlpf HpoolE
    isplitl [HehE]
    · iunfold lessorEpoch
      iexists lpE
      iframe HinvE HehE HpinsE
      ipureintro; exact HlpE
    isplitr
    · ipureintro; omega
    -- (S5c of the promise ghost, ledger 2026-12-10 pg19) the epoch ended (`Demote`'s), the row kept (its floor at most
    -- the old claim, at most the image's)
    iintro %hlm
    ihave ⟨-, %mid, %γa, %f0, #Hm, Hr, %hf⟩ := HrvE $$ %hlm
    isplitl []
    · ileft; iexact HeeE
    iexists mid, γa, f0
    iframe Hm Hr
    ipureintro; omega
  ipersist s
  ihave HnRB : backend.rbOwnIn d'.γB (fun _ => True)
      ((backend.rbData d.P D).insert go!"lease" (((backend.rbData d.P D).lookup go!"lease").getD ∅))
      $$ [HnRB]
  · have hlk : ((backend.rbData d.P D).lookup go!"lease").getD ∅ =
        (Option.filter (fun _ => true) (D.lookup go!"lease")).getD ∅ := by
      rw [rbData_real_lookup d D go!"lease" (by decide)]
      cases D.lookup go!"lease" <;> rfl
    rw [hlk]
    iexact HnRB
  -- the image's lease bucket, kept (opaque from here: the later calls' posts would unfold it)
  generalize hlb : (((backend.rbData d.P D).lookup go!"lease").getD ∅) = lb
  ihave HEv : apply.everOwn E (U ++ recs.map (·.1)) $$ [HEvP HEvK]
  · by_cases hrn : recs = []
    · irevert HEvK
      simp only [if_pos hrn]
      rw [hrn, List.map_nil, List.append_nil]
      iintro H; iexact H
    · irevert HEvP; simp only [if_neg hrn]; iintro H
      cases hl : E.lg
      · exact absurd (hlgf hl).1 hrn
      · iapply apply.everOwn_to_lg _ _ hl $$ H
  -- the new range deleter, `s.kv.Write(traceutil.TODO())` (R4, 2026-11-07): `mvccDeleter` of the
  -- closure, from `KV.Write.contract` at the store handle's dynamic type (`shapes.law`) and `hTODO`
  -- (`lean`'s `lease.rdAt_intro` over `watchableStore.Write.spec`, until then)
  ihave Hrdat : iprop(∃ rd : GoFunc, lease.rdOwn (mvccLeases E.γ) rd ∗ mvcc.api.mvccDeleter rd E.γ) $$ [Hro]
  · haveI := Hp.1
    ihave %Hshd := hsh.1 E.kv E.γ $$ HisM
    obtain ⟨dty, dv, Hdeq, -, hWrC, -⟩ := Hshd
    ihave #HisMd : mvcc.api.isMvcc (interface.mkOk dty dv) E.γ $$ []
    · rw [← Hdeq]; iexact HisM
    iexists _
    iframe Hro
    iunfold mvcc.api.mvccDeleter
    isplitr
    · ipureintro; intro h; injection h with _ _ h3; cases h3
    iintro !> %q %B %Pw %Pre %Q %fw %R %Φ' !> ⟨Hmrd, HmBd, #Hhkd, Hpre, Hrund, HAUd⟩ HΦ'
    ihave #Htpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.traceutil $$ []
    · iPkgInit
    ihave #Hmpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
    · iPkgInit
    rw [Hdeq]
    wp_auto
    wp_apply hTODO as %tr ⟨%Htrnn, Htr⟩
    (try wp_auto)
    wp_apply (hWrC E.γ tr true q B Pw Pre Q fw R)
      $$ [Hmrd Htr HmBd Hpre Hrund HAUd] as %tw ⟨-, HmBd, Htw, HQ⟩
    · iframe #; iframe Hmrd Htr HmBd Hpre Hrund HAUd
      ipureintro; exact Htrnn
    (try wp_auto)
    iapply HΦ'
    iframe HmBd HQ
    icases Htw with ⟨%σw, Htw, HR⟩
    iexists tr, σw
    iframe Htw HR
  (try wp_auto)
  -- `s.kv.Restore(newbe)`: the store over the image's history at the new backend
  -- (`KV.Restore.contract` at the store handle's dynamic type, at `restoreArgs_holds`'s
  -- precondition: no hook yet, no lease live)
  wp_apply hInfo $$ []
  · iexact Hlgz
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  ihave #Hmvpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
  · iPkgInit
  -- (R4, 2026-11-07; auth-lease S3a §5) `KV.Restore`'s pending items are the image's leased keys
  -- (`hnl`: each lease among `Recover`'s live set `Lr`), each short (the log's puts', `Hkey`): its
  -- `leaseOwn` at `Lr` and those items; the model by the mode
  imod (srvKVInvsM_keysA s E γr A') $$ Hkvi HA' with %Hkey
  have hpi : mvcc.pendItems (kvModel γr.kv A') [] =
      mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γr.kv A')) := mvcc.api.pendItems_nil _
  have hit : ∀ it lid, (mvcc.pendItems (srvApi.stAt (kvModel γr.kv A')
      (crevOf γr.kv A')).log []).lookup it = some lid →
      lid ∈ Lr ∧ (it.Key'.length : Int) < 2 ^ 63 - 1 := by
    intro it lid h
    rw [srvApi.stAt_log, hpi] at h
    refine ⟨hnl it.Key' lid h, ?_⟩
    have h' : ((mvcc.findKey it.Key' (mvcc.stateAfter (kvModel γr.kv A'))).bind
        mvcc.kvLease) = some lid := h
    cases hf : mvcc.findKey it.Key' (mvcc.stateAfter (kvModel γr.kv A')) with
    | none => rw [hf] at h'; cases h'
    | some kv =>
      have hk : kv.key = it.Key' := by unfold mvcc.findKey at hf; simpa using List.find?_some hf
      have hl := mvcc.stateAfter_keys Hkey.1 kv (List.mem_of_find?_eq_some hf)
      rw [hk] at hl
      unfold etcdKeyMax at hl
      omega
  ihave Hrun : mvcc.api.hookRun (GF := GF)
      (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True)))) func.nil iprop(True)
      (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True)))) $$ []
  · unfold mvcc.api.hookRun
    rw [if_pos rfl]
    iintro ⟨H, -⟩; imodintro; iexact H
  ihave Hpost : iprop(batchLockInv (GF := GF) (γ.withPh (futPhys π0 d'.γB)) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True))) ={⊤}=∗
      batchLockInv (γ.withPh (futPhys π0 d'.γB)) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True))) ∗ True) $$ []
  · iintro H; imodintro; iframe H
  -- (item 7b K1, F4) the apply thread's share is a quarter (`srvEnvOk`), the tie holding the other
  have hstq : E.stq = (1 : Qp).half.half.half := HenvW.2.2.1.2.1
  -- (d6 round (B) B2, gap (ii)) the lent eighth at the published names: the environment's mirror
  ihave #HsrvLp := Hsrv
  iunfold isServerM at HsrvLp
  icases HsrvLp with ⟨-, -, #HlpS, -⟩
  -- (D1 (b)) the published late names, kept for the reload's law
  ihave #HlpW := HlpS
  iunfold srvLatePub at HlpS
  icases HlpS with ⟨%nmS, #HnmS, %HnmSf⟩
  ihave #HnmL : latePub (GF := GF) ρ.lw nmL $$ [HoL]
  · iunfold lentOut at HoL; icases HoL with ⟨#H, -⟩; iexact H
  iunfold latePub at HnmS HnmL
  icombine HnmS HnmL gives %HnmE
  obtain ⟨-, HnmE⟩ := HnmE
  have HnmE' := Option.some_inj.mp HnmE
  subst HnmE'
  obtain ⟨hnγs, hnγk, hnpre, hnai0⟩ := HnmSf
  ihave HvL : ghostVar (GF := GF) E.γs.st (1 : Qp).half.half.half vL $$ [HvL]
  · rw [← hnγs]; iexact HvL
  -- (item 7b F4) the restore at the apply thread's quarter, in the freed window (`au_restore_tie`)
  have hlA : x.log <+: kvModel γr.kv A' := by
    rw [hxA.1]; exact kvModel_prefix γr.kv A A' hAA'
  have hcA : x.crev ≤ crevOf γr.kv A' := by rw [hxA.2]; exact crevOf_mono γr.kv A A' hAA'
  ihave Hrp : srvApi.restorePreA (GF := GF) E.kv E.γ d d' (E.Pk d)
      (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True))))
      (srvApi.stAt (kvModel γr.kv A') (crevOf γr.kv A')) u Lr (DFrac.own (1 : Qp).half)
      func.nil iprop(True) (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True))))
      iprop(True) iprop(True) iprop(True)
      (fun σ => iprop(⌜σ = srvApi.stAt x.log x.crev⌝ ∗
        srvApi.wStQ E.γs E.stq (srvApi.stAt (kvModel γr.kv A') (crevOf γr.kv A')).log
          (srvApi.stAt (kvModel γr.kv A') (crevOf γr.kv A')).crev ∗
        ghostVar E.γs.st (1 : Qp).half.half.half (kvModel γr.kv A', (none : Option (List mvcc.Change))) ∗
        srvApi.crOwn E.γs (srvApi.stAt (kvModel γr.kv A') (crevOf γr.kv A')).crev ∗ E.Wt none))
      $$ [HwSt HvL HcrO HCp HmO HmB HsF HnH Hrun Hpost HlOwn HlWt]
  · iunfold srvApi.winTieRes at HwTie
    icases HwTie with ⟨%γtw, %HWt, #Hti, -⟩
    rw [hstq, HWt, Hkm.2]
    ihave #Hnx : srvApi.kvNx (GF := GF) γr (kvModel γr.kv A') $$ []
    · iunfold srvApi.kvNx; iexists A'; iframe HA'; ipureintro; exact ⟨rfl, Hkey⟩
    ihave HAU := srvApi.au_restore_tie_link (srvApi.kvNx γr) (srvApi.crevOk γr) Hp E.kv E.γ E.γs _
      (mvccLeases E.γ) γtw x.log (kvModel γr.kv A') x.crev (crevOf γr.kv A') vL hlA hcA
      $$ HkS Hti HwSt HvL HcrO HlWt Hnx HCp
    iapply (srvApi.restorePreA_of_au Hp E.kv E.γ (srvApi.kvNx γr) (srvApi.crevOk γr) E.γs d d' (E.Pk d)
      (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True))))
      (srvApi.stAt (kvModel γr.kv A') (crevOf γr.kv A')) u Lr (DFrac.own (1 : Qp).half)
      func.nil iprop(True) (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True))))
      iprop(True) _ hst.1 rfl hit)
    simp only [srvApi.stAt_log, srvApi.stAt_crev]
    iframe HkS HmO HmB HsF HnH Hrun Hpost HlOwn HAU
  iunfold srvApi.restorePreA at Hrp
  icases Hrp with ⟨-, HmO, HmB, HsF, %Hσ', HnH, HPre, Hrun, Hpost, HX, #Hreq, HlOwn, -, HAU⟩
  -- (D67 step 3b) the resumed compaction's hook is unset (`nil`): no read
  ihave Hrun := mvcc.api.hookRun_lend _ _ _ _ (mvcc.api.storageBL d') $$ Hrun
  haveI := Hp.1
  ihave %Hsh := hsh.1 E.kv E.γ $$ HisM
  obtain ⟨kty, kvv, Hkveq, -, -, -, -, -, -, -, -, -, hRestC, -⟩ := Hsh
  ihave #HisM' : mvcc.api.isMvcc (interface.mkOk kty kvv) E.γ $$ []
  · rw [← Hkveq]; iexact HisM
  rw [Hkveq]
  simp only [interface.mkOk]
  (try wp_auto)
  have hR := (hRestC E.γ d d' (E.Pk d) (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True))))
      (srvApi.stAt (kvModel γr.kv A') (crevOf γr.kv A')) u Lr (DFrac.own (1 : Qp).half)
      func.nil iprop(True) (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True))))
      iprop(True) iprop(True) iprop(True)
      (fun σ => iprop(⌜σ = srvApi.stAt x.log x.crev⌝ ∗
        srvApi.wStQ E.γs E.stq (srvApi.stAt (kvModel γr.kv A') (crevOf γr.kv A')).log
          (srvApi.stAt (kvModel γr.kv A') (crevOf γr.kv A')).crev ∗
        ghostVar E.γs.st (1 : Qp).half.half.half (kvModel γr.kv A', (none : Option (List mvcc.Change))) ∗
        srvApi.crOwn E.γs (srvApi.stAt (kvModel γr.kv A') (crevOf γr.kv A')).crev ∗ E.Wt none)))
  rw [mvcc.api.etcdStorage_val] at hR
  simp only [interface.mkOk] at hR
  wp_apply hR
    $$ [HmO HmB HsF HnH HPre Hrun Hpost HX HlOwn HAU]
    as ⟨HmO, HmB, HoRest, HnH, -, HlOwn, %σ0, %Hσ0, HwSt, HvR, HcrO, HlWt⟩
  · iframe #
    rw [mvcc.api.etcdStorage_hook, mvcc.api.etcdStorage_req]
    iframe HmO HmB HsF HnH HPre Hrun Hpost HX HlOwn
    isplitr
    · ipureintro; exact Hσ'
    isplitr
    · ipureintro; first | (left; rfl) | trivial
    isplitr
    · iexact Hreq
    isplitr
    · ipureintro; exact hit
    iunfold srvApi.auRestore at HAU
    iexact HAU
  simp only [mvcc.api.etcdStorage_hook, srvApi.stAt_log, srvApi.stAt_crev, hpi]
  -- (d6 round (B) B2, gap (ii)) the link re-formed at the swap's state `s'` from what the swap lent and the restored
  -- mirror's eighth (`srvLink_relink_restore`): `p` moves from `st.p` to the snapshot's index (`hp`), the image's log ends
  -- there (`hiA`); the apply thread's lend half back at `false`
  ihave HvR : ghostVar (GF := GF) nmS.γs.st (1 : Qp).half.half.half (kvModel nmS.γk A', (none : Option (List mvcc.Change)))
      $$ [HvR]
  · rw [hnγs, hnγk]; iexact HvR
  ihave #HlbL : srvRLogLb (GF := GF) (lateRN γr.raft.raft nmS) A' $$ []
  · unfold lateRN; rw [hnpre, hnai0]; iexact HA'
  ihave #HinvP : inv applyN (consInv (GF := GF) (γ.withPh π') TRow.triv (srvLink γr.raft.raft ρ.lw)) $$ []
  · iExactEq Hinv; rfl
  -- (2026-12-14) the incoming backend's claim slot: the walk's `⅛` at the image's claim (`hcl`)
  ihave HslN : lpSlotN (GF := GF) γr.raft.raft nmS (γ.withPh π').ph s' $$ [HnSl]
  · iapply lpSlotN_intro γr.raft.raft nmS (γ.withPh π').ph s' A' (by simp only [s']; rw [hnai0]; omega)
    iframe HlbL
    have hA3 : claimOfP d.P D = srvClaimM γr A' := by rw [claimOfP_KB d D]; exact hcl.1
    unfold srvClaimM at hA3
    rw [hnγk, ← hA3]
    iexact HnSl
  imod snap_relink (γ.withPh π') s' γr ρ.lw (snapLink_srvLink γr ρ.lw) nmS (uint.nat st.p) A' none
      (by simp only [s']; have := uint_nat_eq st.p; have := uint_nat_eq sv.Metadata'.Index'; omega)
      (by unfold ixLinkOk; left; simp only [s']; rw [hnai0]; omega) rfl
    $$ HinvP HoL HvR HlbL HslN Hst with ⟨Hst, Hlh⟩
  (try wp_auto)
  -- the post-lock hook of the new names, installed on the new backend
  ihave #HCI' : isServerCI (GF := GF) s (γ.withPh π') ci γr.raft.raft.cl TRow.triv (srvLink γr.raft.raft ρ.lw) CIP $$ []
  · iunfold isServerCI; iframe Hcif Hisci
    rw [show bootEnded (GF := GF) (γ.withPh π') = bootEnded γ from rfl]
    iframe Hend
    iExactEq Hinv; rfl
  -- (D1 (a)) the hook at `HkS`, `TMn` (`snapHookLaw`; default `getTxPostLockInsideApplyHook.spec`)
  wp_apply hHk hGTP s (γ.withPh π') ci γr.raft.raft ρ.lw π' d'.γB d.P $$ [$HCI'] as %g ⟨%Hgnn, #HhkS⟩
  wp_apply hSTP d'.γB d.P (mvcc.api.mvccW d'.gx) (batchLockInv (γ.withPh π') (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True)))) (fun _ => iprop(True)) d'.be
      (1 : Qp).half func.nil g $$ [HnOh HnH Hwb1] as ⟨HnOh, HnH⟩
  · iframe #; iframe HnOh HnH
    iunfold backend.wbTok; iexact Hwb1
  (try wp_auto)
  -- `s.consistIndex.ConsistentIndex()` (logged): read through the new backend's meta reads
  -- (2026-11-29, the meta-read fix) at the meta reader's slot: the pool's spare and the share
  -- `bkRPool` no longer holds
  ihave HslN : metaSlot (GF := GF) d'.γB d.P d'.be $$ [HnRX HnOX]
  · iunfold metaSlot; iframe HnRX HnOX
  ihave HmB' := HmetaN $$ %(mvcc.api.mvccW d'.gx) %d'.be HnB HslN
  ihave Hab' : applyBackend (GF := GF) (γ.withPh π') ci
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
        #d'.be) $$ [Hown HmB']
  · iunfold applyBackend; iframe Hown
    iapply (applyMeta_of_at (γ.withPh π') d'.γB d.P d'.be _ rfl rfl rfl rfl) $$ HmB'
  wp_apply (wp_ci_get (Rw := TRow.triv) hCIg _ (γ.withPh π') ci _ rt s' rfl (srvLink γr.raft.raft ρ.lw)
      (lkMoveK_srvLink (γ.withPh π') γr.raft.raft ρ.lw)) $$ [Hst Hab' Hrtm]
      as ⟨Hst, Hab', Hrtm⟩
  · iframe #; iframe Hst Hab' Hrtm
    -- (keepfix (c) step 1, #50) the loaded pair, the image's, at the mirror (D1 (b): `snapReloadLaw`)
    iright; imodintro
    iapply (hRl _ _ sv.Metadata'.Index' tI rt hrt)
    isplitr
    · imodintro; iexact HcpI
    isplitr
    · imodintro; iexact HrtC
    iexact HlpW
  wp_apply hU64 as %fl5 -
  wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [fl5]
  isplitr
  · ipureintro; rfl
  iintro %fsl5 ⟨-, -⟩
  (try wp_auto)
  wp_apply (lc := 2) hInfo $$ []
  · iexact Hlgz
  -- `oldbe := s.be; s.be = newbe` under `bemu`'s write side (`srv_be_swap`)
  imod (lc_fupd_elim_later (E := ⊤) (P := bemuP s E.γbe E.γlv 1)) $$ Hlc1 Hbm with Hbm
  -- (mrm-noax, 2026-12-05, coordinator-E #50 7433436655) the new backend's members buckets never claimed: their
  -- claim tokens made permanent (`rbNoClaim`), for the new backend's facts and the cluster's `Recover`
  ihave HnTok := (backend.rbClaimToks_set d'.γB d.P (fun _ => True)
    (fun n => membership.memberBkts n ∨ ¬ membership.memberBkts n)
    (fun n => ⟨fun _ => Classical.em _, fun _ => trivial⟩)).1 $$ HnTok
  icases (backend.rbClaimToks_split d'.γB d.P membership.memberBkts (fun n => ¬ membership.memberBkts n)
    (fun _ h1 h2 => h2 h1)).1 $$ HnTok with ⟨HnTokM, HnTok⟩
  imod backend.rbClaimToks_noClaim d'.γB d.P membership.memberBkts _ $$ HnTokM with #HnNC
  ihave #HnRO : srvBeRO (GF := GF) d' $$ []
  · iunfold srvBeRO; iexists d'.gx, _, (fun _ => iprop(True)); rw [hP']
    isplitr
    · iexact HnB
    isplitr
    · iExactEq Hhv0; rw [backend.hvWInit_of_wf (KBReal_hvWfD_of_metaIs d hmeta hcl.2)]
    isplitr
    · iexact HnPool
    isplitr
    · iexact HnNC
    isplitr
    · ipureintro; exact ⟨hmbP.1, hmbP.2.1⟩
    ipureintro; exact hP.2.2.1
  ihave Hbo := Hbo $$ Hlh Hub
  imod srv_be_swap s E γp d' $$ HWP HdfOff Hbm Hbo HnRO HnS HrtM HnOB Hlc2
    with ⟨%dold, %Hdold, Hbefull, ⟨%d2, %Hd2, HoMon⟩, HoAT, #HoRO, HoPl, HoOB, HlvF, Hlh, Hub, Hbeback⟩
  (try wp_auto)
  icases Hbeback $$ Hbefull with ⟨Hbm, HbeA, HγbeA⟩
  wp_apply sync.RWMutex.wp_Unlock $$ [$Hbl Hbm] as Hbr
  · iframe #; inext; iexact Hbm
  (try wp_auto)
  -- `s.r.storage.Release(snapshot)`: the snapshot's index taken, the older files released
  -- (restart S6a) the removal counter at the index plus one (`snapRmM`)
  imod (mono_nat_own_update (uint.nat sv.Metadata'.Index' + 1) (by word)) $$ Hγt with ⟨Hγt, #Htk⟩
  -- (wal-link L3) the WAL contract's `Release` law, at the apply thread's share (`rnWalTokA`): the
  -- records read (`rnDur_read_au`), the snapshot's record from `notifyc`'s first receive
  iunfold rnWalTokA at HwT
  icases HwT with ⟨%st0, #Hst0, Hwo, Hwap, #Hdur, Hrdw, #Hsave, #Hsdo, %Hsdo1, #Hcb, #HbcA, #Hhn⟩
  icombine Hstpf Hst0 gives %Hsteq
  have Hsteq' : st0 = interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.storage.ty) #stp := by
    first | exact Hsteq.symm | exact Hsteq.2.symm
  subst Hsteq'
  icases Hsws with ⟨%hd, #Hsws'⟩
  ihave %Hss := isWalStorage_ss_agree (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.storage.ty) #stp) hd γw.wal.h ss γw.ss $$ [Hsws' Hsave]
  · iframe Hsws' Hsave
  subst Hss
  ihave %Hsok := isWalStorage_ok _ _ _ $$ Hsave
  obtain ⟨si, Hsieq⟩ := Hsok
  ihave HRAU := rnDurK_read_au γw.node γw.id γw.walK γw.wal.h $$ Hdur Hwap
  ihave #HRel := rnRelease_spec _ γw.wal.h γw.ss _ Hsieq q sn smp DFrac.discard DFrac.discard
      sv.Metadata' γw.node γw.id (config.snapDirOf cfg.DataDir') γd img (snapRmM γt) iw mw (token γw.wal.app) Hmw $$ Hsave
  have Hsieq0 := Hsieq
  simp only [interface.mkOk, GoInterface.ok.injEq] at Hsieq
  subst Hsieq
  wp_apply HRel $$ [Hwo Hrdw HRAU] as %rerr ⟨Hwo, Hrdw, -, -, Hwap, %Hrerr⟩
  · iframe Hwo Hrdw HRAU Hwrec; iframe #
    iintro !> %j %hj
    iunfold snapRmM
    iapply monoNatLbOwn_le (uint.nat j + 1) (by word) $$ Htk
  have hrerr : rerr = GoInterface.nil := by
    rcases Hrerr with h | h
    · exact h
    · exact absurd (hsop.1 γw.ss) h
  subst hrerr
  ihave HwT : rnWalTokA γw (srvRAddr s) q $$ [Hwo Hwap Hrdw]
  · iunfold rnWalTokA; iexists _; iframe Hst0 Hwo Hwap Hdur Hrdw Hsave Hsdo Hcb HbcA Hhn; ipureintro; exact Hsdo1
  (try wp_auto)
  -- `s.alarmStore.Recover(schema.NewAlarmBackend(lg, newbe))`: the alarm store on the new backend
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  wp_apply hNAB as %ab ⟨%abl, %Habl, #Hablg, #Hablb, %Hablnn⟩
  subst Habl
  ihave #Halpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm $$ []
  · iPkgInit
  icases toks_take d'.γB.wb 2 1 (by omega) $$ Hwb2' with ⟨Hwb2', Hwba⟩
  ihave HnRB := backend.rbOwnIn_part (GF := GF) _ (fun _ => True) _ $$ HnRB
  -- (prove-ps2-v3alarm, 2026-11-24) the alarm bucket's claim token, apart from the auth buckets'
  -- (recover-b5 B5, 2026-12-04) and the cluster's buckets', for the cluster's `Recover`
  -- (mrm-noax, 2026-12-05) of the members buckets' none left (`rbNoClaim` above): the `cluster` bucket's
  ihave HnTok := backend.rbClaimToks_sub d'.γB d.P (fun n => ¬ membership.memberBkts n)
    (fun n => (n = go!"alarm" ∨ authBkts n) ∨ n = go!"cluster") (fun n h => by
        simp only [authBkts, auth.authBkts, membership.memberBkts] at h ⊢
        rcases h with (rfl | rfl | rfl | rfl) | rfl <;> decide) $$ HnTok
  icases (backend.rbClaimToks_split d'.γB d.P (fun n => n = go!"alarm" ∨ authBkts n) (· = go!"cluster")
      (fun n h1 h2 => by
        simp only [authBkts, auth.authBkts] at h1
        subst h2
        rcases h1 with h1 | h1 | h1 | h1 <;> revert h1 <;> decide)).1
    $$ HnTok with ⟨HnTok, HnTokC⟩
  icases (backend.rbClaimToks_split d'.γB d.P (· = go!"alarm") authBkts (fun n h1 h2 => by
      subst h1; simp [authBkts, auth.authBkts] at h2)).1 $$ HnTok with ⟨HnTokA, HnTok⟩
  -- (#89 piece E) the old store, out of the rest resource's alarm tie (its set: `Recover` resets it)
  iunfold srvAlarmTie at HoAl
  icases HoAl with ⟨%S0, HoAl, -⟩
  ihave HoAl : alarmBeOn al d.be $$ [HoAl]
  · iunfold alarmBeOn; iexists S0; iexact HoAl
  wp_apply hAR al d.be abl sfv.lg d'.be d'.γB d.P (mvcc.api.mvccW d'.gx)
      (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True)))) (1 : Qp).half
      (fun _ => True) ((backend.rbData d.P D).insert go!"lease" lb) (kvAlarms γr.kv.c0 A') CorruptionCheck.noSpaceOnly trivial
      (by simp [mvcc.KBReal.P, mvcc.restBuckets]) halbi.1 halarm.2
    $$ [HoAl HnOh Hwba Hwa2 HnRB HnPl HthT HnTokA]
    as %aerr ⟨%Haerr, HnAl, HnOh, HnPl, HthT, HnRB, -⟩
  · iframe #; iframe HoAl HnOh HnRB HnPl HthT HnTokA
    isplitr
    · ipureintro; exact Hlgnn
    isplitr
    · ipureintro; exact Hablnn
    isplitl [Hwba]
    · iunfold backend.wbTok; iexact Hwba
    isplitl [Hwa2]
    · iunfold backend.wbTok; iexact Hwa2
    ipureintro
    rw [GMap.lookup_insert_ne _ _ (by decide)]
    exact ⟨by rw [halarm.1]; rfl, kvAlarms_nodup _ _⟩
  -- the recovered alarm bucket is the image's: no override
  rw [GMap.insert_id _ go!"alarm" _ (by rw [GMap.lookup_insert_ne _ _ (by decide)]; exact halarm.1)]
  subst Haerr
  (try wp_auto)
  -- `s.authStore.Recover(schema.NewAuthBackend(lg, newbe))` (the named premise)
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  wp_apply hNAuB as %aub ⟨%aubl, %Haubl, #Haublg, #Haublb⟩
  subst Haubl
  -- (the mvcc merge) the apply thread's reader token of the new backend is `apply.bkRT d'` (the open
  -- law's, strict M1); `lean`'s `writerOwn_rt` (mvcc's internal) dropped
  -- (P6.2, 2026-11-03, F9) `Recover` by the mode (`wp_authRecoverM`): off, `authRecoverOk`; on,
  -- the glue: the apply thread's auth row moves to the new backend, the new backend's idle auth
  -- buckets, auth reader slots and a quarter of its open token go to the realization, the old
  -- backend's quarter comes back
  ihave #Habl : ablOn (GF := GF) aubl d'.be sfv.lg $$ []
  · iunfold ablOn; iframe Haublb Haublg
  ihave #Hapkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
  · iPkgInit
  imod (backend.plHook_persist (GF := GF) d'.γB g) $$ HnH with #HplRO
  wp_apply (wp_authRecoverM s ast aubl sfv.lg E γr ua A A' d d' (mvcc.api.mvccW d'.gx)
      (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True)))) g
      ((backend.rbData d.P D).insert go!"lease" lb) hkb hany hon
      (snapAuthImgR_of _ γr d.P D A A' hauthI) hAA' (by rw [hP']; exact halbi.2) Hlgnn Hgnn hRecOn)
    $$ [HauR HoAu Hauar HnOh HnPl HthT HnRB HnRA HnTok HoOh]
    as ⟨HnAu, HnOh, HnPl, HthT, HnRB, HoOh, Hauar⟩
  · rw [hP']; iframe #; iframe HauR HoAu Hauar HnOh HnPl HthT HnRB HoOh
    iunfold authRdSlots; rw [hP']
    iframe HnRA
    iexact HnTok
  ihave HnPl : backend.bkRPool (GF := GF) d'.γB d.P d'.be $$ [HnPl]
  · rw [← hP']; iexact HnPl
  (try wp_auto)
  -- `s.cluster.SetBackend(schema.NewMembershipBackend(lg, newbe))`
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  wp_apply hNMB as %mbl ⟨#Hmblg, #Hmblb⟩
  icases toks_take d'.γB.wb 1 1 (by omega) $$ Hwb2' with ⟨-, Hwbm⟩
  ihave #Hmempkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  wp_apply hCSB cl d.be mbl sfv.lg d' (mvcc.api.mvccW d'.gx) (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True))))
      (srvOpenQ E.authMode) (snapKeepS E.authMode)
      ((backend.rbData d.P D).insert go!"lease" lb) (membership.memUrls (memBoot γr.raft.raft.boot))
      (fun n h => snapKeepS_cluster _ n h) (by rw [hP']; exact hmbP.1) (by rw [hP']; exact hmbP.2.1)
      (by rw [hP']; exact hmbP.2.2)
    $$ [HoCl HnOh Hwbm HnRB] as ⟨HnCl, HnOh, HnRB⟩
  · -- (2026-11-02, the backend-auth-split stage; P6.2) at the kept buckets, given back idle
    ihave HnRB := backend.rbOwnIn_part (GF := GF) _ (snapKeepS E.authMode) _ $$ HnRB
    rw [hP']; (try rw [hgx']); iframe #; iframe HoCl HnOh HnRB
    isplitr
    · ipureintro; exact Hlgnn
    isplitl [Hwbm]
    · iunfold backend.wbTok; iexact Hwbm
    ipureintro
    refine ⟨?_, ?_, ?_⟩ <;>
      rw [GMap.lookup_insert_ne _ _ (by decide)]
    · exact hmemb.1
    · exact hmemb.2.1
    · exact hmemb.2.2
  (try wp_auto)
  -- `go func() { … oldbe.Close() … }()`: the old backend closed, every share of its open token back
  imod ((typedPointsto_dfractional (GF := GF) lg_ptr sfv.lg).dfractional_persist (DFrac.own 1))
    $$ lg with #Hlgp
  have hdd : dold = d := (srvBkTie_inj d dold (hkb.symm.trans Hdold)).symm
  subst dold
  -- (strict M1) the old backend's open token, whole: the constructors' half, the pool's shares,
  -- the store's (`storageRest`, `Restore`'s) and the server's two readers'
  iunfold apply.bkRT at HoAT
  icases HoAT with ⟨-, HoS1⟩
  iunfold apply.bkRT at HoMon
  icases HoMon with ⟨-, HoS2⟩
  have hd2 : d2.γB = d.γB := congrArg Prod.fst Hd2
  rw [hd2, mvcc.api.etcdStorage_rest]
  -- (the backend-auth-split stage) with the old backend's pool's shares; (2026-11-29, the meta-read
  -- fix) and its meta reader's, from the old `applyMeta` (the protocol's names were the old backend's)
  ihave ⟨%Bo, %HBo⟩ := isServerM_names _ _ _ _ _ _ _ (CIP := CIP) (HkS := HkS) (TMs := TMo) $$ Hsrv
  obtain ⟨hBo, hBo1, hBo2⟩ := HBo
  have hBod : Bo = d := srvBkTie_inj Bo d (hBo.symm.trans hkb)
  subst Bo
  ihave HoMeta := applyMeta_share γ _ d.γB hBo1 hBo2 $$ Hmo
  ihave HoPl := backend.bkRPool_shares d.γB d.P d.be $$ [HoPl HoMeta HoOB]
  · iframe HoPl HoMeta HoOB
  icases HoPl with ⟨-, HoPs⟩
  ihave HoO1 : backend.bOpen (GF := GF) d.γB 1 $$ [HoOh HoPs HoRest HoS1 HoS2]
  · iapply (backend.bOpen_one_pool d.γB).2
    iframe HoOh HoPs
    iapply (rdStock_split2 _).2
    iframe
  iunfold srvBeRO at HoRO
  icases HoRO with ⟨%gxo, %Pko, %Pro, #HoB, -⟩
  wp_apply wp_fork $$ [oldbe HoO1]
  · wp_apply wp_with_defer as %defer2 defer2
    (try wp_auto)
    wp_apply hInfo $$ []
    · iexact Hlgz
    (try wp_auto)
    -- (R2b-3c part 2) the old backend with its stop channels, at their client resources
    iunfold srvStopChans at HoSC
    icases HoSC with ⟨#HbC, #HsC⟩
    ihave #HbC := backend.isBackendS_isBackend _ _ _ _ _ _ d.be $$ HbC
    -- (D11 (b) layer 2) `Close` at the backend's held resources, the trivial request
    icases backend.isBackend_S d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γ (TMo γ.ph d.γB d.P iprop(True) (fun _ => iprop(True))))
      d.be $$ HbC with ⟨%Pkh, %Sv, %HkC, #HbS⟩
    wp_apply hClose d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γ (TMo γ.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) Pkh Sv
      (fun _ => iprop(True)) HkC d.be iprop(True) iprop(True) $$ [HoO1] as %cerr ⟨-, Hcerr⟩
    · iframe #; iframe HoO1
      isplitr
      · itrivial
      iapply backend.commitReq_true
    -- (R2b-3c) the old backend's file and what its stopped lock held, given back by `Close`,
    -- dropped (the snapshot's replaces it)
    icases Hcerr with ⟨%Dc, -, (⟨%h, -⟩ | %h)⟩
    rotate_left
    · exact absurd hsop.2.2 h
    have hcerr : cerr = GoInterface.nil := h
    subst hcerr
    (try wp_auto)
    wp_apply hInfo $$ []
    · iexact Hlgz
    (try wp_auto)
    ipureintro; trivial
  (try wp_auto)
  -- `s.cluster.Recover(api.UpdateCapability)`: the image's members
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  ihave #Hapipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api $$ []
  · iPkgInit
  have himg' : membership.clusterImageOk
      ((backend.rbData d.P D).insert go!"lease" lb) memI := by
    unfold membership.clusterImageOk at himg ⊢
    rw [GMap.lookup_insert_ne _ _ (by decide), GMap.lookup_insert_ne _ _ (by decide),
      GMap.lookup_insert_ne _ _ (by decide)]
    exact himg
  -- (2026-11-02, the backend-auth-split stage) the cluster's buckets idle, for its read
  icases (rbOwnIn_keep_split (GF := GF) E.authMode d'.γB _).1 $$ HnRB
    with ⟨HnRC, HnRB⟩
  ihave HnRB := backend.rbOwnIn_part (GF := GF) _ _ _ $$ HnRB
  ihave HoVt := membership.clusterVerTie_mono cl (fun h => apply.clusterVerIn_congr
    (show ((backend.rbData d.P D).insert go!"lease" lb).lookup go!"cluster" =
        (backend.rbData d.P D).lookup go!"cluster" by
      rw [GMap.lookup_insert_ne _ _ (by decide)]) (hverk h)) $$ HoVt
  wp_apply hCRec cl d' (mvcc.api.mvccW d'.gx) (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True)))) (fun _ => iprop(True))
      ((backend.rbData d.P D).insert go!"lease" lb) _ memI (membership.memUrls (memBoot γr.raft.raft.boot)) himg' hurl hmsz hvoters
      (by rw [hP']; exact hmbP.2.2) (by rw [hP']; exact hmbP.1) (by rw [hP']; exact hmbP.2.1)
    $$ [HnCl HnPl HthT HnRC HnTokC HoMem HoVt] as ⟨HnCl, HnPl, HthT, HnRC, -, HnMem, HnVt⟩
  · rw [hP']; (try rw [hgx']); iframe Hclgz; iframe #; iframe HnCl HnPl HthT HnRC HnTokC HoMem HoVt
  (try wp_auto)
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  -- `s.r.transport.RemoveAllPeers()`
  ihave #Hrhpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp $$ []
  · iPkgInit
  -- (J8a-6, 2026-11-01) no `R`s come back, nor do the `AddPeer`s below take any: the peers borrow
  -- from the transport's pool (until J8a-7, 2026-11-01, the peers' no-remote facts went back to
  -- the transport, D22 J-T)
  wp_apply hRAP γn t c rs $$ [Htlive] as Htlive
  · iframe #; iframe
  (try wp_auto)
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  -- `for _, m := range s.cluster.Members() { … s.r.transport.AddPeer(m.ID, m.PeerURLs) }`
  -- (2026-12-11) `Members()` of the image's members (`Recover`'s `clusterMem`), the directory's (`membersDirOk`)
  ihave #Hmbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  wp_apply (members_wp_dir hMem cl memI ps dir Hmembers) $$ [HnMem] as %msl ⟨%mps, %Hmps, Hmsl, Hmso, HnMem⟩
  · iframe #; iframe HnMem
  icombine HnMem HnVt as HnMem
  (try wp_auto)
  ihave %Hmsll := ownSlice_len _ _ _ $$ Hmsl
  simp only [List.length_map] at Hmsll
  ihave IH2 : iprop(∃ (n : w64) (mm : Loc) (L : List w64), "i" ∷ i_ptr ↦ n ∗ "m" ∷ m_ptr ↦ mm ∗
      "#s" ∷ s_ptr ↦□ s ∗
      "Htlive" ∷ trLive γn t c L ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z msl.len ∧ L.length ≤ (sint.Z n).toNat⌝ ∗
      "%Hcov" ∷ ⌜∀ (k : Nat) (p : Loc × w64), k < (sint.Z n).toNat → mps[k]? = some p →
        p.2 ≠ idm → p.2 ∈ L⌝) $$ [i m s Htlive]
  · iexists W64 0, _, []
    iframe i m s Htlive
    ipureintro
    refine ⟨⟨by decide, by have := Hmsll.2; word, by simp⟩, fun k p hk _ _ => ?_⟩
    exact absurd hk (by simp)
  iapply wp_fupd
  wp_join (iprop(∃ (L : List w64), "#s" ∷ s_ptr ↦□ s ∗
      "Hmsl" ∷ msl ↦* List.map Prod.fst mps ∗
      "Hmso" ∷ ([∗list] p ∈ mps, memberDirIs (GF := GF) dir p.fst p.snd) ∗
      "Htlive" ∷ trLive γn t c L ∗
      "%Hcov" ∷ ⌜∀ f, (netRh γn).member f → f ≠ idm → f ∈ L⌝))
    at (App (App (App (Val doFor) _) _) _) with [Hmsl Hmso IH2]
    as ⟨%L, #s, Hmsl, Hmso, Htlive, %Hcov⟩
  · wp_for IH2
    -- (the merge with lean, 2026-12-08) the loop's test can come out as `#(decide P) = #true`: normalized
    wp_if_destruct
    all_goals (try (replace Hif : sint.Z n < sint.Z msl.len := of_decide_eq_true (go.intoVal_inj Hif)))
    all_goals (try (replace Hif : ¬ sint.Z n < sint.Z msl.len := of_decide_eq_false (go.intoVal_inj Hif)))
    all_goals (try simp only [if_decide_bool_eq_false, if_decide_bool_eq_true, Hif, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte, ite_true, ite_false])
    all_goals (try wp_auto)
    · obtain ⟨px, Hpx⟩ : ∃ px, mps[(sint.Z n).toNat]? = some px :=
        ⟨_, List.getElem?_eq_getElem (by unfold sint.nat at Hmsll; word)⟩
      have Hmx : (mps.map Prod.fst)[(sint.Z n).toNat]? = some px.1 := by
        rw [List.getElem?_map, Hpx]; rfl
      have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z msl.len := ⟨Hn.1, Hif⟩
      have Hn1 : (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 := by
        unfold sint.nat at Hmsll; word
      have Hpxps : px.2 ∈ ps := by
        rw [← Hmps]; exact List.mem_map.2 ⟨px, List.mem_of_getElem? Hpx, rfl⟩
      simp only [Hbnd, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index _ (sint.Z n) _ _ px.1 Hn.1 $$ [Hmsl] as Hmsl
      · iframe Hmsl; ipureintro; exact Hmx
      icases (BigSepL.bigSepL_lookup_acc_impl
          (Φ := fun _ (p : Loc × w64) => memberDirIs (GF := GF) dir p.1 p.2) Hpx)
        $$ Hmso with ⟨Hmo, Hmso⟩
      iunfold memberDirIs at Hmo
      icases Hmo with ⟨%Hmnn, %mpu, %mcu, %mil, %mnm, %mpus, %mcus, Hmid, Hmpu, Hmil, Hmnm, Hmcu, Hmpus, Hmcus, %Hmok⟩
      (try wp_auto)
      wp_apply hMID s idm $$ []
      · iframe #
      (try wp_auto)
      wp_if_destruct
      · ihave Hmso : iprop([∗list] p ∈ mps, memberDirIs (GF := GF) dir p.1 p.2)
            $$ [Hmso Hmid Hmpu Hmil Hmnm Hmcu Hmpus Hmcus]
        · ihave Hmso := Hmso $$ %(fun (_ : Nat) (p : Loc × w64) => memberDirIs (GF := GF) dir p.1 p.2)
          iapply Hmso
          · iintro !> %k %y %_ %_ H; iexact H
          · iunfold memberDirIs
            isplitl []
            · ipureintro; exact Hmnn
            iexists mpu, mcu, mil, mnm, mpus, mcus
            iframe; ipureintro; exact Hmok
        wp_for_post
        iframe
        iexists n + W64 1, _, L
        iframe
        iframe s
        ipureintro
        refine ⟨⟨by word, by word, by omega⟩, ?_⟩
        rw [Hn1]
        exact membersCov_step mps _ L L _ px Hpx Hcov (fun _ h => h) (fun h => absurd rfl h)
      · have Hpid : px.2 ≠ idm := by simpa using Hif
        obtain ⟨Hne, Hpl, Hown, Hpm⟩ :=
          addPeer_dir γn dir hdir hdok ps hps px.2 Hpxps mpus Hmok
        wp_apply (hAP γn t c L px.2 mpu (DFrac.own 1) mpus Hne Hpl Hown
            (by rw [hlid]; exact fun h => Hpid h.symm) Hpm) $$ [Htlive Hmpus]
          as ⟨Htlive, Hmpus⟩
        · iframe Htlive Hmpus
        (try wp_auto)
        ihave Hmso : iprop([∗list] p ∈ mps, memberDirIs (GF := GF) dir p.1 p.2)
            $$ [Hmso Hmid Hmpu Hmil Hmnm Hmcu Hmpus Hmcus]
        · ihave Hmso := Hmso $$ %(fun (_ : Nat) (p : Loc × w64) => memberDirIs (GF := GF) dir p.1 p.2)
          iapply Hmso
          · iintro !> %k %y %_ %_ H; iexact H
          · iunfold memberDirIs
            isplitl []
            · ipureintro; exact Hmnn
            iexists mpu, mcu, mil, mnm, mpus, mcus
            iframe; ipureintro; exact Hmok
        wp_for_post
        iframe
        iexists n + W64 1, _, L ++ [px.2]
        iframe
        iframe s
        ipureintro
        refine ⟨⟨by word, by word, by simp only [List.length_append, List.length_singleton]; omega⟩, ?_⟩
        rw [Hn1]
        exact membersCov_step mps idm L (L ++ [px.2]) _ px Hpx Hcov
          (fun x hx => List.mem_append_left _ hx) (fun _ => List.mem_append_right _ (by simp))
    · wp_join_done
      iexists L
      iframe
      iframe s
      ipureintro
      exact membersCov_done γn dir hdir ps hps mps Hmps idm L (sint.Z n).toNat
        (by have h1 : mps.length = (sint.Z msl.len).toNat := Hmsll.1; omega) Hcov
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  -- the progress at the snapshot
  wp_apply hGT $$ [Hsm] as -
  · iframe #
  (try wp_auto)
  wp_apply hGI $$ [Hsm] as -
  · iframe #
  (try wp_auto)
  ihave #Hsm0 := Hsm
  iunfold smOpt at Hsm
  icases Hsm with (%Hsmnil | Hsmp)
  · exfalso; rw [Hsmnil.2] at hi; simp at hi
  iunfold smPts at Hsmp
  icases Hsmp with ⟨%spc, %spi, %spt, %suf2, %Hsmnn, #HsC, #Hsc, -⟩
  iunfold epConfState at Hcs0
  icases Hcs0 with ⟨Hcs0, -⟩
  (try wp_auto)
  -- `s.uberApply = s.NewUberApplier()`
  -- (#89 piece E) the store recovered holds the alarm set of the image's log: `Get` answers of it
  ihave #HalG := alarmGetIs_st hAG al d'.be (kvAlarms γr.kv.c0 A') $$ [$Halpkg $HisAl]
  ihave #HquotaBe := apply.quotaBackend_of_isBackend _ _ _ _ _ $$ HnB
  wp_apply hNUA s sfv.lg al cl _ _ _ _ _ fg quota wad (DFrac.own (1 : Qp).half)
      (alarmSt al d'.be (kvAlarms γr.kv.c0 A')) (kvAlarms γr.kv.c0 A')
    $$ [HbeA HnAl] as %ua' ⟨HbeA, HnAl, %up', %opts', %Hua', %Hopts', Hube⟩
  · iframe #; iframe HbeA HnAl
  ihave Hube : iprop(∀ (E1 : apply.AEnv GF) (γk1 : KVNames) (γ1 : ApplyNames) (ci1 : Loc) (cl1 : Cluster),
      apply.backendOptsOk E1 (srvApi.srvChan (γ.withPh (futPhys π0 d'.γB)) ρ.lw) opts' -∗ srvLpCtx s γk1 γ1 ci1 cl1 E1 -∗
      apply.uberIs E1 (srvApi.srvChan (γ.withPh (futPhys π0 d'.γB)) ρ.lw) up' opts' ∗ apply.uberOwn E1 (srvApi.srvChan (γ.withPh (futPhys π0 d'.γB)) ρ.lw) up' (apply.alarmChain E1.authOn (alarmHas (kvAlarms γr.kv.c0 A') alarmTyNoSpace) false))
      $$ [Hube]
  · iintro %E1 %γk1 %γ1 %ci1 %cl1 Hbo Hlp
    icases Hube $$ %E1 %(srvApi.srvChan (γ.withPh (futPhys π0 d'.γB)) ρ.lw) %γk1 %γ1 %ci1 %cl1 Hbo Hlp with ⟨Hu, Ho⟩
    rw [alarmHas_corrupt_of_noSpaceOnly halarm.2]
    iframe Hu Ho
  ihave HnAl := srvAlarmAt_intro al d'.be _ (kvAlarms γr.kv.c0 A') halarm.2 halarm.1 $$ HnAl
  (try wp_auto)
  -- the deferred "applied snapshot" log and the gauge's `Dec`
  wp_apply hU64 as %fd1 -
  wp_apply hU64 as %fd2 -
  wp_apply hGI $$ [Hsm0] as -
  · iframe #
  wp_apply hU64 as %fd3 -
  wp_apply hGT $$ [Hsm0] as -
  · iframe #
  wp_apply hU64 as %fd4 -
  wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [fd1, fd2, fd3, fd4]
  isplitr
  · ipureintro; rfl
  iintro %fsld ⟨-, -⟩
  (try wp_auto)
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  wp_apply HDec
  (try wp_auto)
  subst Hua'
  imodintro
  wp_pures
  iapply HΦ
  iframe Hrcv HthT Hboot Hrtm Hclh Hle
  ihave HnPl : backend.bkRPool (GF := GF) d'.γB d'.P d'.be $$ [HnPl]
  · rw [hP']; iexact HnPl
  ihave #HnB2 : backend.isBackendS (GF := GF) d'.γB d'.P (mvcc.api.mvccW d'.gx)
      (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True))))
      (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True)))) iprop(True)
      d'.be $$ []
  · rw [hP']; iexact HnBS
  ihave #HnSz2 : mvcc.keySized (GF := GF) d'.γB d'.P d'.be $$ []
  · iapply HkSz'
  -- (R2b-3d) the new backend's file at the backend path (`OpenSnapshotBackend`'s)
  ihave #HnFile' : backend.bFile (GF := GF) d'.γB (config.backendPathOf cfg.DataDir') $$ []
  · iexact HnFile
  -- (R2b-3c part 2) the new backend with its stop channels
  ihave #HnSCE : backend.isStopChans (GF := GF) d'.γB d'.P (mvcc.api.mvccW d'.gx)
      (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True)))) d'.be $$ []
  · rw [hP']; iexact HnSC
  iunfold snapWalkPost
  rw [hlb]
  isplitr [HwT]
  rotate_left
  · iexact HwT
  iexists d', π0, g, up', opts', L, spc, jf, γcf, w0, RD0, up, sfv.lg, ua
  isplitr
  · ipureintro
    obtain ⟨h1, h2, h3⟩ := Hopts'
    exact ⟨hP', rfl, hcm', rfl, hbr', Hcov, Hgnn, h1, h2.trans Hkveq.symm, h3⟩
  iunfold srvBemuReaderAt
  iframe
  iframe #

end proof
end EtcdGrove
end Perennial
