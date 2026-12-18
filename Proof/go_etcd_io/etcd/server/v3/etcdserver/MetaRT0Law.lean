/- Lean-first (no Rocq counterpart).

**`bootstrapBackend.metaRT0.law` from the real backend** (I-B, I-CU; W68 lead 3, ledger 2026-12-13, codex-1 #92
7681022792 §3). The conclusion `bootMetaAtRT0` is one combined read of the opened backend:
- `ReadTx()` returns the shared read transaction `b.readTx`, by the backend's `ReadTx` spec.
- `RLock` takes the reader's slot `metaSlot` and holds the transaction (`mvcc.rtTok`); beside it the token holds
  `ciRaftTerm γ.ci 0` and the apply thread's half at a boot-window state, used once: the boot view's loan for the two
  meta keys (`bootLend`, `metaReader_gate`) and, at the lock, the currency of the names for the raft-term key
  (`rt_cur`: the protocol's half of the committed hook keys, with its raft-term row, agrees with the held read's,
  and the pending history cell pins the key). The raft-term read is `rt_metaRangeR`'s at the held view.
- `RUnlock` gives the slot back, with the rest of the token.
Defs tier: a theorem over specs, linked where `bootstrapBackend`'s restart proofs are. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaSnapLaw
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaReadRBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootMetaRT0

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
  _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage backend

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (I-B, I-CU; W68 lead 3) **`bootstrapBackend.metaRT0.law` from the real backend.** -/
theorem bootstrapBackend.metaRT0_real
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.metaRT0.law (GF := GF) := by
  intro γA Rw Lk
  iintro ⟨#Hinv, #Hepkg⟩
  iintro !> %γB %P %Hp %W %Pk %b %Pr #Hb
  obtain ⟨hci, hhkc, hrs⟩ := Hp
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  iunfold bootMetaAtRT0
  isplitr
  · ipureintro; rfl
  iintro !> %s %hs
  iunfold isMetaBackendRL
  iexists ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty, #b⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ !> - HΦ
  wp_apply (hRT γB P W Pk Pr b) $$ [$Hbpkg $Hb] as %rt #Hrtf
  iapply HΦ
  iunfold metaReadTxR
  iintro !> %Φ' !> ⟨⟨Hsl, Hrt0⟩, Hthr⟩ HΦ'
  iunfold metaSlot at Hsl
  icases Hsl with ⟨Hrd, Ho⟩
  iapply wp_fupd
  wp_apply (hRL γB P W Pk Pr b rt rdOpen) $$ [$Hbpkg $Hb $Hrtf $Hrd $Ho] as ⟨%rtx, %rv, Hh, Ho⟩
  iunfold rtHeld at Hh
  icases Hh with ⟨%nm, Hh⟩
  -- the currency of the names, at the lock: the held view's raft-term key is the opened one
  icases rtHeldN_fkRd γB P b rtx rv $$ Hh with ⟨Hh, #Hfk⟩
  ihave %HhR := fkRd_hkRdV γB P rv $$ Hfk
  imod (rt_cur (Rw := Rw) γA γB P rv.1 s hhkc hrs (rtHeldN γB P b rtx nm rv)
      (fun d => rtHeldN_hkc γB P b rtx rv d) Lk) $$ Hinv Hthr Hrt0 Hh with ⟨Hthr, Hrt0, Hh, %Hrk⟩
  have hrk : metaRaftTermOf rv.1 = γA.ph.rk0 := by rw [← hkRk_hkData hci]; exact Hrk
  have hv : vOf P rv mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes =
      dget rv.1 go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes :=
    HhR _ _ (ciKeys_hk_rt hci) (BParams.ok_of_not_okKey (by decide))
  iapply HΦ'
  iexists iprop(iprop(mvcc.rtTok γB P b rtx nm rv rdOpen ∗ ciRaftTerm γA.ci (W64 0)) ∗
    applyThread γA s)
  isplitl [Hh Ho Hrt0 Hthr]
  · iunfold mvcc.rtTok; iframe Hh Ho Hrt0 Hthr
  isplitr
  · -- the meta keys: the boot view's reads, lent from the pure view by the apply thread's half
    ihave #HL := bootLend (Lk := Lk) γA s hs $$ Hinv
    iapply metaReader_gate $$ HL
    iunfold metaReader
    isplitr
    · repeat imodintro
      iapply rt_metaView hUR hID hName hSafe γA γB P hci hhkc W Pk Pr b rt rtx rv rdOpen _ Prod.fst
        (Or.inl ⟨rfl, rfl⟩) (⊤ \ ↑applyN) (fun _ => iprop(True)) (ciRaftTerm γA.ci (W64 0))
        $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
    · repeat imodintro
      iapply rt_metaView hUR hID hName hSafe γA γB P hci hhkc W Pk Pr b rt rtx rv rdOpen _ Prod.snd
        (Or.inr ⟨rfl, rfl⟩) (⊤ \ ↑applyN) (fun _ => iprop(True)) (ciRaftTerm γA.ci (W64 0))
        $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
  isplitr
  · repeat imodintro
    iapply svRangeSpec_frame
    iapply svRangeSpec_frame
    iapply rt_svRangeP hUR hID hName hSafe γB P hci W Pk b rt rtx rv rdOpen Pr $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
  isplitr
  · repeat imodintro
    iapply metaRangeSpecR_frame
    rw [← hrk]
    iapply rt_metaRangeR hUR hID hName hSafe γB P hci W Pk Pr b rt rtx rv rdOpen rv.1
      (ciRaftTerm γA.ci (W64 0)) hv $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
  · iintro !> %Φ'' !> !> ⟨⟨Ht, Hrt0⟩, Hthr⟩ HΦ''
    iunfold mvcc.rtTok at Ht
    icases Ht with ⟨Hh, Ho⟩
    ihave Hh := rtHeld_intro γB P b rtx rv $$ Hh
    wp_apply (hRU γB P W Pk Pr b rt rtx rv) $$ [$Hbpkg $Hb $Hrtf $Hh] as Hrd
    iapply HΦ''
    iunfold metaSlot
    iframe Hrd Ho Hrt0 Hthr

end laws

end EtcdGrove
end Perennial
