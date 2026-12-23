/- (#101 items 4 and 10, d4-status-srv, 2026-12-21) **The server's calls of `Status`, from the reader's view**: every
callee of `v3rpc.statusCallee`, under the per-call loan `defragCall s E` (level 0 and the live backend reader), from
`isServerReadM` (its `srvStatusRO`: the whole configuration, the alarm store and the cluster; the committed and
applied indices' invariants; the logger) and the linked specs of the server, the backend, the version adapter and
the trust boundary `AlarmMember.String.implOk`. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintStatusRPC
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1800000

noncomputable section

namespace Perennial.EtcdGrove.CorruptionCheck

open Iris Iris.BI Iris.ProofMode Net EtcdPb etcd_dist mvcc.api
open go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- A frozen alarm member's `String()` returns (the trust boundary `AlarmMember.String.implOk`). -/
theorem alarmStrOk_of_mem [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
    (p : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ⊢
      (∃ (j : w64) (k : w32), alarmMemAt p j k) -∗ v3rpc.alarmStrOk p := by
  iintro #Hpp ⟨%j, %k, #Hm⟩
  iunfold alarmMemAt at Hm
  iunfold v3rpc.alarmStrOk
  iintro !> %Φ - HΦ
  iapply (AlarmMember.wp_String p (alarmMemOf (j, k))) $$ [] [HΦ]
  · iframe #
  inext
  iintro %str -
  iapply HΦ
  itrivial

/-- **`statusCalleeAt` from the reader's view** (any auth setting). -/
theorem statusCalleeAt_of_read [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (au : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReadM au s E γr ⊢ □ statusCalleeAt s E (fun _ => True) := by
  iintro ⟨#Hp, #Hr⟩
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hpp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  iunfold isServerReadM at Hr
  icases Hr with ⟨%v, #Hv⟩
  iunfold srvReadFieldsAtM at Hv
  icases Hv with ⟨-, -, -, -, -, -, -, -, -, #Hlga, #Hlgz, -, -, -, #Happ, -, #Hcom, -, -, -, -, -, -, -, -, -, -,
    #Hsro, -⟩
  iunfold srvStatusRO at Hsro
  icases Hsro with ⟨⟨%cfg, #Hcfg⟩, ⟨%al, #Hala, #Halis⟩, ⟨%cl, #Hcla, #Hrc⟩⟩
  iunfold statusCalleeAt
  iintro !> !> %va #Hva
  iunfold v3rpc.statusCallee
  isplitr
  · -- `CommittedIndex`
    iintro !> %Φ HP HΦ
    iapply (EtcdServer.wp_CommittedIndex s γr) $$ [] [HΦ HP]
    · iframe #
    inext
    iintro %x -
    iapply HΦ; iexact HP
  isplitr
  · -- `AppliedIndex`
    iintro !> %Φ HP HΦ
    iapply (EtcdServer.wp_AppliedIndex au s E γr) $$ [] [HΦ HP]
    · iframe #
    inext
    iintro %x -
    iapply HΦ; iexact HP
  isplitr
  · -- `Backend`: the real backend, its sizes over its metrics' invariant
    iintro !> %Φ ⟨Hlt, Hrd, Hlv⟩ HΦ
    iapply (EtcdServer.wp_Backend s E.γbe E.γlv none) $$ [Hrd] [HΦ Hlt Hlv]
    · iframe #; iframe Hrd
    inext
    iintro %b ⟨Hrd, -, %d, %Hb, #Hro⟩
    obtain ⟨Hb, -⟩ := Hb
    iapply HΦ
    unfold defragCall defragLive
    iframe Hlt Hrd Hlv
    iexists d.be
    isplitr
    · ipureintro; exact Hb
    iunfold srvBeRO at Hro
    icases Hro with ⟨%gx, %Pk, %Pr, #Hib, -⟩
    ihave #Hmi := backend.metricsInv_of_isBackend _ _ _ _ _ _ $$ Hib
    iunfold v3rpc.beSizesOk
    isplitr
    · iintro !> %Φ' - HΦ'
      iapply (backend.backend.wp_Size d.be) $$ [] [HΦ']
      · iframe #
      inext
      iintro %n -
      iapply HΦ'; itrivial
    · iintro !> %Φ' - HΦ'
      iapply (backend.backend.wp_SizeInUse _ _ _ _ _ d.be) $$ [] [HΦ']
      · iframe #
      inext
      iintro %n -
      iapply HΦ'; itrivial
  isplitr
  · -- `IsLearner`: the static cluster's members are voters (`false`); nothing is claimed of it here
    iintro !> %Φ HP HΦ
    iapply (EtcdServer.IsLearner.spec_static EtcdServer.wp_IsLearner s cl) $$ [] [HΦ HP]
    · iframe #
    inext
    iintro -
    iapply HΦ; iframe HP
  isplitr
  · -- `Config`: the whole configuration, read-only
    iintro !> %Φ HP HΦ
    iapply (EtcdServer.wp_Config s DFrac.discard cfg) $$ [] [HΦ HP]
    · iframe #
    inext
    iintro -
    iapply HΦ; iexact HP
  isplitr
  · -- the adapter's `GetStorageVersion`, under the loan
    iintro !> %Φ ⟨Hlt, Hrd, Hlv⟩ HΦ
    iapply (serverVersionAdapter.wp_GetStorageVersion va s v.lg E.γbe E.γlv lvPoolShare)
      $$ [Hlt Hrd Hlv] [HΦ]
    · iframe #; iframe
    inext
    iintro %x ⟨Hrd, Hlv, Hlt, Hx⟩
    iapply HΦ
    unfold defragCall defragLive
    iframe Hrd Hlv Hlt Hx
  isplitr
  · -- the adapter's `GetDowngradeInfo`
    iintro !> %Φ HP HΦ
    iapply (serverVersionAdapter.wp_GetDowngradeInfo va s cl) $$ [] [HΦ HP]
    · iframe #
    inext
    iintro %d ⟨%tv, %en, Hd, %hen⟩
    iapply HΦ
    iframe HP
    iright
    iexists tv, en
    iframe Hd
    ipureintro; exact hen
  · -- `Alarms`, with only the store's lock: frozen members, each with its `String()`
    iintro !> %Φ HP HΦ
    iapply (EtcdServer.wp_Alarms s al (· = []) none) $$ [] [HΦ HP]
    · iframe #
    inext
    iintro %sl ⟨%ps, %l, %S, Hsl, Hms, -⟩
    ihave Hms := alarmMemAts_pairs ps l $$ Hms
    iapply HΦ
    iframe HP
    iexists ps, (DFrac.own 1)
    iframe Hsl
    iapply (BigSepL.bigSepL_impl) $$ Hms
    iintro !> %k %x %- Hm
    iapply (alarmStrOk_of_mem x) $$ Hpp Hm

end Perennial.EtcdGrove.CorruptionCheck

end
