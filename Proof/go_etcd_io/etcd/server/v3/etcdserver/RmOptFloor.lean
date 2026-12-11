/- Lean-first (no Rocq counterpart).

**A lent start's removal facts' supply from the store's floor raise** (#92 P15 (b) (C), E 7617223469; γco 7617400540;
the credit E 7618405276; d4-hSC rmopt2, 2026-12-11): `rmOpt_of_floor`, `SrvLent.rmOpt` (`SnapOwnLSnap.lean`, what
`wp_StartL` takes) at the canonical lent mode of a data store's member (`srvLentOf`, `SrvLentTie.lean`), from the store's
law `dataFloorDur.law` (`robust/DataFloorDurLaw.lean`, proved by `dataFloorDur_holds`), the client's KBout and its index
reader (the meta index: `SrvLentAt`'s last row).

Go: `snapshot` commits the KV (server.go:2144) at a consistent index at least the applied index `ai`, then `SaveSnap`
and `Release` (:2165) remove the snapshot files below `ai`. The commit's synced data (`srvKVSyncedAt`) is the current
backend's, which `srvSnapResL`'s rows hold at the mode's tag (the view's inode) with the mode's current open (`L.Bk`:
its saved output and code's half of `γco`); the store's ticket (`srvLiveTkS`) holds the store, its view at `run true`
and the free take ticket. The law raises the floor, the removal counter and the ticket's ceiling to `ai` and gives the
store's `dbIdxLb` (the mode's `Sv`) and the removal facts below `ai`; the rows go back, the ceiling `max x0 ai` still
under `max c0 a` (`ai ≤ a`).

Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLentTie
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapOwnLSnap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataFloorDurLaw

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- The stop channels at the mode tag `t` hold the tag. -/
theorem srvStopChansM_tag (t : Option Fs.Ino) (cl : Cluster) (γA : ApplyNames) (d : mvcc.KBReal) :
    srvStopChansM (GF := GF) t cl γA d ⊢ backend.bModeTag d.γB t := by
  unfold srvStopChansM backend.isStopChansM backend.isStopChansAtM
  iintro ⟨-, %sc, %dc, %γsc, %γdc, -, -, -, -, -, #Ht⟩
  iexact Ht

/-- **A lent start's supply from the store's floor raise** (see the file header). -/
theorem rmOpt_of_floor (RD : IProp GF) (S : SrvData GF) (c0 : Nat) (s0 : Loc)
    (hfl : dataFloorDur.law S.cl)
    (hKB : ∀ Dl Dc D, S.cl.KBc Dl Dc ∗ S.cl.Out D ⊢ ⌜S.cl.idx D ≤ S.cl.idx Dl ∧ S.cl.idx D ≤ S.cl.idx Dc⌝)
    (hidx : ∀ (D : backend.Data) (m : MetaCI), metaIs D m → S.cl.idx D = uint.nat m.1) :
    SrvLent.rmOpt (some (srvLentOf RD S c0 s0)) := by
  intro s E γA cl a ai hai
  unfold srvRmSup
  rw [srvSnapResL.eq_2]
  dsimp only [srvLentOf]
  iintro !> Hsy Hlc Rt Hnc
  iunfold srvKVSyncedAt at Hsy
  icases Hsy with ⟨%B, %D, %k, %t, %HB, #Hsync⟩
  obtain ⟨HBt, Hmeta, Hk⟩ := HB
  icases Rt with ⟨%i, %J, %d, %al, %dd, %Htie, #Hsc, Hbo, #Hal, #Hdd, Hp, Hbf, Htk, HBk⟩
  have hBd : B = d := srvBkTie_inj B d (HBt.symm.trans Htie)
  subst hBd
  ihave #Htag := srvStopChansM_tag _ _ _ _ $$ Hsc
  iunfold srvLiveTkS at Htk
  iunfold srvLiveTk at Htk
  icases Htk with ⟨#Hdd', ⟨%Hr, #Hst, #Hb, #Hwb, Hro, Ha, Hv, ⟨%x0, Ht, %hx0⟩, #Hsd, #Hstep, #Hsyn⟩, #Himg⟩
  iunfold srvLentBk at HBk
  icases HBk with ⟨%o, %gout, #Hgout, #Hsp, Hcur⟩
  ihave Hco : dataCurO S.g (.run true) o $$ [Hcur]
  · iunfold dataCurO
    ileft
    isplitr
    · ipureintro; rfl
    iexact Hcur
  have hle : uint.nat ai ≤ S.cl.idx D := by
    rw [hidx D (k, t) Hmeta]
    simp only
    word
  imod (hfl hKB S.c S.g S.γt (.run true) J i o D ai x0 _ gout hle) $$ Hlc Hst Hv Hco Hwb Hsync Htag Hgout Hsp Ht Hnc
    with ⟨Hnc, Hv, Hco, Ht, #Hlb, #Hrm⟩
  iunfold dataCurO at Hco
  icases Hco with (⟨-, Hcur⟩ | %Hlv)
  rotate_left
  · obtain ⟨j, hj⟩ := Hlv
    cases hj
  imodintro
  iframe Hnc
  isplitl [Hbo Hp Hbf Hro Ha Hv Ht Hcur]
  · iexists i, J, _, al, dd
    isplitr
    · ipureintro; exact Htie
    iframe Hsc Hbo Hal Hdd Hp Hbf
    isplitl [Hro Ha Hv Ht]
    · iunfold srvLiveTkS
      iunfold srvLiveTk
      iframe Hdd' Hst Hb Hwb Hro Ha Hv Hsd Hstep Hsyn Himg
      isplitr
      · ipureintro; exact Hr
      iexists (max x0 (uint.nat ai))
      iframe Ht
      ipureintro
      have : uint.nat ai ≤ uint.nat a := by word
      omega
    iunfold srvLentBk
    iexists o, gout
    iframe Hgout Hsp Hcur
  isplitr
  · iexact Hlb
  iintro !> %j %hj
  iapply Hrm
  ipureintro
  word

/-- `rmOpt_of_floor` with the index reader from the member's tie (`SrvLentAt`'s last row), as the link has it. -/
theorem rmOpt_of_floorAt (RD : IProp GF) (S : SrvData GF) (c0 : Nat) (s0 : Loc) (γr : ReadNames) (nid : w64)
    (hfl : dataFloorDur.law S.cl)
    (hKB : ∀ Dl Dc D, S.cl.KBc Dl Dc ∗ S.cl.Out D ⊢ ⌜S.cl.idx D ≤ S.cl.idx Dl ∧ S.cl.idx D ≤ S.cl.idx Dc⌝)
    (hAt : SrvLentAt (srvLiveTkS s0 S c0) (dataRmG S.c S.g) (srvLentBk S) s0 γr nid c0 S) :
    SrvLent.rmOpt (some (srvLentOf RD S c0 s0)) :=
  rmOpt_of_floor RD S c0 s0 hfl hKB hAt.2.2.2.2.1

end proof

end EtcdGrove
end Perennial
