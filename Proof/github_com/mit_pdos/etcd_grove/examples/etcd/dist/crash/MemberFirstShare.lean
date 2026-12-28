/- Lean-first (no Rocq counterpart).

# P3: the first generation from the start's share (`memberFirst_of_share.law`)

`memberFirst_of_share_law_holds` proves P3's law `memberFirst_of_share.law` (`MemberCrashBoot.lean`) for a
deployment of the first class's auth mode (auth off, as `clusterStartDCC`'s `Hcls.1`), well formed, at a receipt
bound up to `etcdSteps` (`clusterStartDCC`'s `Hrb`): `clusterStartDCC`'s `hFirst` is
`fun c i => memberFirst_of_share_law_holds Hd Hcls.1 Hrb c boot i`.

* the cluster's facts: the share's `clusterFactsOf c d.cfg.auth`, at auth off `memberGen`'s `clusterFacts`;
* `memberFirst`'s slice: the share's `memberSliceOf` (its store index `xsOf d.ids c.idx …` and names `c.idx id`,
  `c.cok id`, `c.rev id`, `c.reg id`), the index the store's log name by `xsOf_at` (the prefixes distinct, `Hd`);
* `memberFirst`'s `wal.bootRes`: the member's areas fresh, `walAreasFresh_boot` over the machine's file start
  resources (`fsStartResG`, the body of `wp_walAreas` as an update) at its data directory (`ServerStart`);
* `memberDistFacts`: the share's address facts (B4 S8: and the slice's `nodeBootG`). The share's `memberNamesShare` is dropped (the law's note).

A linking module (`etc/tier-linking.txt`): the law is stated in the linking module `MemberCrashBoot`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberCrashBoot
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.WalAreas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section crash

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

/-- **The machine's fresh areas from its file start resources** (`wp_walAreas`'s body as an update): the
data directories `Ds` of the machine's start state `st` (`etcdWalAreasInit`), distinct and fitting, give each
its `memberAreasFresh`. -/
theorem walAreas_upd [GoGlobalContext] [go.BasicIntoValInj] {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
    [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (hPre : AbsDiskGpreS GF)
    (hsat : Fs.FsStepSat (Fs.NoIoErr allIo)) (hsatL : Fs.FsStepSat (Fs.NoMapLockErr allIo))
    (hsatM : Fs.FsStepSat (Fs.NoFileMax allIo))
    (st : Fs.OsState) (hfs : Fs.FsInit st)
    (Ds : List GoString) (hDs : Ds.Nodup) (hW : etcdWalAreasInit st Ds)
    (hF : ∀ d ∈ Ds, Fs.DirFits (srvWalDirOf d))
    (hrb : ReceiptBoundLe GF (2 ^ 62)) :
    ⊢ Fs.osInv (L := hG.goose_localGS) -∗
      Fs.osShared (L := hG.goose_localGS) st.fs.roots (st.fs.treeDur, []) ={⊤}=∗
      [∗list] d ∈ Ds, memberAreasFresh0 (GF := GF) d := by
  have hR : Fs.RootsOk st.fs.roots := hfs.2.2.2.1
  have htw : Fs.TreeWf st.fs.roots st.fs.treeDur := hfs.2.2.2.2.1
  iintro #Hinv Ht
  unfold Fs.osShared
  icases Ht with ⟨#Hsh, #Hab, Hperms, #-, Hall⟩
  unfold Fs.osCallPerms
  have hmemJ : ∀ j : Fs.Ino, (∃ r, (r, j) ∈ st.fs.roots) →
      j ∈ (GMap.toList (Fs.Hist.now (st.fs.treeDur, []))).map (·.1) := by
    rintro j ⟨r, hrj⟩
    have hj : j ∈ st.fs.treeDur := htw.1 j (Fs.Reach.root _ _ hrj)
    cases hl : st.fs.treeDur !! j with
    | none => have := (GMap.mem_iff _ _).1 hj; rw [hl] at this; cases this
    | some x => exact List.mem_map.2 ⟨(j, x), (GMap.mem_toList _ _ _).2 hl, rfl⟩
  have hmemM : ∀ r j, (r, j) ∈ st.fs.roots → GMap.delete [] (Fs.permMap st.fs.roots) !! r = some () := by
    intro r j hrj
    have hne : ([] : GoString) ≠ r := by
      obtain ⟨cs, hcs, -, hrc⟩ := (hR.2.2 _ hrj).1
      intro h0
      rw [← h0] at hrc
      cases cs with
      | nil => exact hcs rfl
      | cons c cs => simp [joinPath] at hrc
    rw [GMap.lookup_delete_ne _ hne]
    exact Fs.permMap_lookup st.fs.roots _ (.inr ⟨j, hrj⟩)
  iapply (walAreasFresh_boot hPre hsat hsatL hsatM st.fs.roots (st.fs.treeDur, []) rfl hR hrb Ds
    ((GMap.toList (Fs.Hist.now (st.fs.treeDur, []))).map (·.1)) (GMap.delete [] (Fs.permMap st.fs.roots))
    hDs (fun d hd => (hW d hd).1) hF
    (fun d hd => by
      obtain ⟨j, hrj, hsl⟩ := (hW d hd).2.1
      exact ⟨j, hrj, hmemJ j ⟨_, hrj⟩, hsl⟩)
    (fun d hd => by
      obtain ⟨j, hrj, he⟩ := (hW d hd).2.2
      exact ⟨j, hrj, hmemJ j ⟨_, hrj⟩, he⟩)
    (fun d hd => by
      obtain ⟨j, hrj, -⟩ := (hW d hd).2.1
      exact hmemM _ j hrj)
    (fun d hd => by
      obtain ⟨j, hrj, -⟩ := (hW d hd).2.2
      exact hmemM _ j hrj)) $$ Hinv Hsh Hab Hall Hperms

set_option maxHeartbeats 1600000 in
/-- **P3's `memberFirst_of_share.law` holds** at a well-formed deployment with auth off and a receipt bound up to
`etcdSteps` (see the file header). -/
theorem memberFirst_of_share_law_holds [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [go_etcd_io.etcd.client.v3.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    {d : Deployment} (Hd : d.WellFormed) (Hauth : d.cfg.auth = false)
    (Hrb : receiptBound etcdDistGF ≤ etcdSteps) (c : ClusterNames) (boot : List LogEntry) (i : Nat) :
    memberFirst_of_share.law c d boot i := by
  intro L m σ hL hm Hσ
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst hL
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, ⟨fl, lc, nh, gs, th, cr⟩⟩
  have hrb : ReceiptBoundLe etcdDistGF (2 ^ 62) := ⟨by unfold etcdSteps at Hrb; omega⟩
  obtain ⟨-, -, -, -, hnames⟩ := Hd.members
  have hnl : m.name.length ≤ 200 := by
    have := hnames m (List.mem_of_getElem? hm); unfold typed.maxNameLen at this; exact this
  have hgetD : d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩ = m := by
    rw [List.getD_eq_getElem?_getD, hm]; rfl
  -- the member's id among the deployment's, whose prefixes are distinct: its store index is its log name
  have hidmem : d.ids.getD i (W64 0) ∈ d.ids := by
    rw [ids_getD d i m hm]; exact List.mem_of_getElem? (ids_getElem? d i m hm)
  obtain ⟨Hpfxnd, -, -⟩ := idPfxsOf_ok d.ids Hd.idsLow.1 Hd.idsLow.2
  have Hx : xsOf d.ids c.idx (idPfxOf (W16 (uint.Z (d.ids.getD i (W64 0))))) =
      (c.idx (d.ids.getD i (W64 0))).slog :=
    xsOf_at _ _ Hpfxnd _ hidmem
  unfold memberShareD memberPcD memberPc memberGen memberDistFacts
  rw [Hauth]
  iintro Hshare Hfs Hgs
  icases Hshare with ⟨%cret, %-, #Hcf, #Hpeers, Hslice, #Haddr, -⟩
  unfold Net.fsStartResG
  icases Hfs with ⟨#Hos, -, Htree⟩
  imod (walAreas_upd (hG := hG) ⟨etcdDistGF_allG⟩ etcdFsExts_sat etcdFsExts_satL etcdFsExts_satM (extLocal Fs.fsExt σ.world)
    Hσ.1 [memberDataDir m.name] (List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩) Hσ.2
    (fun dd hdd => by
      rw [List.mem_singleton.1 hdd]
      exact dirFits_srvWalDirOf_memberDataDir m.name hnl) hrb) $$ Hos Htree with Hareas
  icases BigSepL.bigSepL_cons.1 $$ Hareas with ⟨Hwa, -⟩
  -- (B4 S10) the areas settled: `wal.bootRes0`
  ihave Hboot : wal.bootRes0 (GF := etcdDistGF) (memberCfgD d i) $$ [Hwa]
  · iunfold wal.bootRes0
    have hdd : (memberCfgD d i).DataDir' = memberDataDir m.name := by simp only [memberCfgD, memberDirCfg, hgetD]
    have hww : (memberCfgD d i).DedicatedWALDir' = srvWalDirOf (memberCfgD d i).DataDir' := by
      simp only [memberCfgD, memberDirCfg, hgetD]
    rw [hdd]; rw [hdd] at hww
    isplitr
    · ipureintro; exact hww
    iexact Hwa
  imodintro
  simp only [memberClD, memberClOf, memberIdD, clusterFactsOf, memberSliceOf]
  -- (B4 S8) the node's boot token, copied out of the slice for `memberDistFacts`
  -- (#90 pg13) the slice's registration right dropped (a crash first start runs at the mode `none`)
  icases Hslice with ⟨Hslice, -⟩
  iunfold etcdstart.memberSlice at Hslice
  icases Hslice with ⟨⟨Hp, Hkf, ⟨#Hnbg, Hrs, Hv⟩, Hsd⟩, Hw, Hst, Ht⟩
  isplitr []
  isplitr [Hgs]
  · isplitl []
    · iexact Hcf
    ileft
    iapply memberFirst_L
    unfold memberFirst
    iexists xsOf d.ids c.idx (idPfxOf (W16 (uint.Z (d.ids.getD i (W64 0))))), c.idx (d.ids.getD i (W64 0)),
      c.cok (d.ids.getD i (W64 0)), c.rev (d.ids.getD i (W64 0)), c.reg (d.ids.getD i (W64 0))
    isplitr [Hp Hkf Hrs Hv Hsd Hw Hst Ht Hboot]
    · ipureintro; exact Hx
    isplitl [Hp Hkf Hrs Hv Hsd Hw Hst Ht]
    · iunfold etcdstart.memberSlice
      iframe Hp Hkf Hnbg Hrs Hv Hsd Hw Hst Ht
    · iexact Hboot
  · iexact Hgs
  · isplitl []
    · iexact Hpeers
    isplitl []
    · iexact Haddr
    · iexact Hnbg

end crash

end etcd_dist
end EtcdGrove
end Perennial

end
