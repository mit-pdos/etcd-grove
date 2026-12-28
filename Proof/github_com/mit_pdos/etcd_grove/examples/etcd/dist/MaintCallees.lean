/- **The server's calls of `Defragment` and `Status`, as the handlers' callees** (`v3rpc.defragCallee`,
`v3rpc.statusCallee`), over the server's specs, at the resources the served methods lend them: the header's revision
resource `revRd E.γ true` with `defragCall s E` (#102 item 6, 2026-12-22; `Status`'s moved from
`MaintStatusCalleeLinked.lean`, #101 items 4 and 10). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintStatusRPC
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__CommittedIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__AppliedIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Backend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__IsLearner
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Config
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Alarms
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Defragment
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.serverVersionAdapter__GetStorageVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.serverVersionAdapter__GetDowngradeInfo
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Size
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__SizeInUse
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmMember__String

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

/-- **The server's `Defragment` as `maintenanceServer.Defragment`'s callee**, over its spec, at the resources the
handler lends it: the header's revision resource, whose level 0 the call takes, with the version pool's reader slot of
`bemu` and its share of the live flag. -/
theorem defragCallee_of_spec [ThreadBoundLe GF (2 ^ 30 - 1)] [ReceiptBoundLe GF (2 ^ 63)]
    (hDef : EtcdServer.Defragment.spec (GF := GF) (hG := hG)) (s : Loc) (E : apply.AEnv GF) (γp : WTNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvDfReady s E.γbe E.γlv ∗ srvWTPool E γp ⊢
      □ v3rpc.defragCallee s iprop(mvcc.api.revRd E.γ true ∗ defragCall s E) := by
  iintro ⟨#Hpkg, #Hready, #Hpool⟩
  unfold v3rpc.defragCallee defragCall
  iintro !> %Φ !> ⟨Hrev, Hrd, Hg⟩ HΦ
  icases (mvcc.api.revRd_true_iff E.γ).1 $$ Hrev with ⟨Hsl, Hlt⟩
  iapply (hDef s E γp lvPoolShare) $$ [Hlt Hrd Hg] [HΦ Hsl]
  · iframe; iframe #
  inext
  iintro %err ⟨#Herr, Hrd, Hg, Hlt⟩
  iapply HΦ
  iframe Hrd Hg Herr
  iapply (mvcc.api.revRd_true_iff E.γ).2
  iframe

/-- A frozen alarm member's `String()` returns (the trust boundary `AlarmMember.String.implOk`). -/
theorem alarmStrOk_of_mem (hStr : AlarmMember.String.spec (GF := GF) (hG := hG)) (p : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ⊢
      (∃ (j : w64) (k : w32), alarmMemAt p j k) -∗ v3rpc.alarmStrOk p := by
  iintro #Hpp ⟨%j, %k, #Hm⟩
  iunfold alarmMemAt at Hm
  iunfold v3rpc.alarmStrOk
  iintro !> %Φ - HΦ
  iapply (hStr p (alarmMemOf (j, k))) $$ [] [HΦ]
  · iframe #
  inext
  iintro %str -
  iapply HΦ
  itrivial

/-- **`statusCalleeAt` from the reader's view** (any auth setting), over the server's specs: `GetStorageVersion`
takes the thread's level 0 out of the header's revision resource and gives it back. -/
theorem statusCalleeAt_of_specs
    (hCI : EtcdServer.CommittedIndex.spec (GF := GF) (hG := hG))
    (hAI : EtcdServer.AppliedIndex.spec (GF := GF) (hG := hG))
    (hBe : EtcdServer.Backend.spec (GF := GF) (hG := hG))
    (hSU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hSz : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hIL : EtcdServer.IsLearner.spec (GF := GF) (hG := hG))
    (hCf : EtcdServer.Config.spec (GF := GF) (hG := hG))
    (hSV : serverVersionAdapter.GetStorageVersion.spec (GF := GF) (hG := hG))
    (hDI : serverVersionAdapter.GetDowngradeInfo.spec (GF := GF) (hG := hG))
    (hAl : EtcdServer.Alarms.spec (GF := GF) (hG := hG))
    (hStr : AlarmMember.String.spec (GF := GF) (hG := hG))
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
    iapply (hCI s γr) $$ [] [HΦ HP]
    · iframe #
    inext
    iintro %x -
    iapply HΦ; iexact HP
  isplitr
  · -- `AppliedIndex`
    iintro !> %Φ HP HΦ
    iapply (hAI au s E γr) $$ [] [HΦ HP]
    · iframe #
    inext
    iintro %x -
    iapply HΦ; iexact HP
  isplitr
  · -- `Backend`: the real backend, its sizes over its metrics' invariant
    iintro !> %Φ ⟨Hrev, Hrd, Hg⟩ HΦ
    iapply (hBe s E.γbe E.γlv none) $$ [Hrd] [HΦ Hrev Hg]
    · iframe #; iframe Hrd
    inext
    iintro %b ⟨Hrd, -, %d, %Hb, #Hro⟩
    obtain ⟨Hb, -⟩ := Hb
    iapply HΦ
    unfold defragCall
    iframe Hrev Hrd Hg
    iexists d.be
    isplitr
    · ipureintro; exact Hb
    iunfold srvBeRO at Hro
    icases Hro with ⟨%gx, %Pk, %Pr, #Hib, -⟩
    ihave #Hmi := backend.metricsInv_of_isBackend _ _ _ _ _ _ $$ Hib
    iunfold v3rpc.beSizesOk
    isplitr
    · iintro !> %Φ' - HΦ'
      iapply (hSz d.be) $$ [] [HΦ']
      · iframe #
      inext
      iintro %n -
      iapply HΦ'; itrivial
    · iintro !> %Φ' - HΦ'
      iapply (hSU _ _ _ _ _ d.be) $$ [] [HΦ']
      · iframe #
      inext
      iintro %n -
      iapply HΦ'; itrivial
  isplitr
  · -- `IsLearner`: the static cluster's members are voters (`false`); nothing is claimed of it here
    iintro !> %Φ HP HΦ
    iapply (EtcdServer.IsLearner.spec_static hIL s cl) $$ [] [HΦ HP]
    · iframe #
    inext
    iintro -
    iapply HΦ; iframe HP
  isplitr
  · -- `Config`: the whole configuration, read-only
    iintro !> %Φ HP HΦ
    iapply (hCf s DFrac.discard cfg) $$ [] [HΦ HP]
    · iframe #
    inext
    iintro -
    iapply HΦ; iexact HP
  isplitr
  · -- the adapter's `GetStorageVersion`, under the loan
    iintro !> %Φ ⟨Hrev, Hrd, Hg⟩ HΦ
    icases (mvcc.api.revRd_true_iff E.γ).1 $$ Hrev with ⟨Hsl, Hlt⟩
    iapply (hSV va s v.lg E.γbe E.γlv lvPoolShare) $$ [Hlt Hrd Hg] [HΦ Hsl]
    · iframe #; iframe
    inext
    iintro %x ⟨Hrd, Hg, Hlt, Hx⟩
    iapply HΦ
    unfold defragCall
    iframe Hrd Hg Hx
    iapply (mvcc.api.revRd_true_iff E.γ).2
    iframe
  isplitr
  · -- the adapter's `GetDowngradeInfo`
    iintro !> %Φ HP HΦ
    iapply (hDI va s cl) $$ [] [HΦ HP]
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
    iapply (hAl s al _ none) $$ [] [HΦ HP]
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
    iapply (alarmStrOk_of_mem hStr x) $$ Hpp Hm

end Perennial.EtcdGrove.CorruptionCheck

end
