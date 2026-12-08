/-
**The server's commit certificate law, its store half** (`notes/etcd-dist-d6.md` §13.10.4, "`kbIcLaw_srvICF`,
sketched", steps 1, 3, 5-7 and the close 9; d6 step a3, 2026-12-08). Lean-first.

At a commit point of a backend `bk` whose row is published (the server's `Ir := srvRow …` in `metaTMR`, in the batch
lock's invariant `Pk`, which `obsInX` holds), the committed data `S`'s `Key` bucket is mvcc's image of a KV model of
a committed raft prefix at the published names, at a permitted compaction revision (`srvIcKV`). With no step and no
later credit: the store's share is the row's quarter (`srvShareQ`, in hand through `Pk`, decision (i) of
`d6-2b-3b4-plan.md` §7 A), the store's state comes from `kvsN` (`kvStoreInv`, timeless conjunct-wise:
`persistent.law`), and mvcc's `mvccImage_commitE.law` runs at `kbIcLaw`'s mask without `kvsN`. The inputs come back
as they were. No `consInv` is opened: the store's invariant already holds its log's raft witness (`kvNx`).

**Not the whole of `srvICF`'s image (`bkImgAny`), and why** (d6 step a3's report, 2026-12-08): `bkImg` at `S` is
at `S`'s own stored index `mm.1` (`imageRestAt`'s first conjunct), and between an entry's `writes_done` (`eff = p =
k = i`, the batch lock's `Pk` closed at the old `mm`, `EtcdServer__applyEntryNormal.lean`'s `hook_pre`) and the next
commit's pre-commit hook (`ci_hook_backend_run`, which saves `i`) the lock's holder has `obsInX` at data with entry
`i`'s writes and the stored index `mm.1 < i`: not an image at `mm.1` when the entry wrote. `kbIcLaw` quantifies over
every `obsInX`, so no proof of it at `bkImgAny` exists over today's protocol (13.10.4's step 4, "`mm.1 ∈ [eff, p]` by
`commitOk`", holds at a save, not as an invariant). The rest of `bkImg` (`imageRestAt`'s rest buckets, `confRowW`,
`confAt`, `bkTermRow`, `crevOf`) is in no resource the law can read either.

Untrusted and server-internal: none of these names is in an axiom's text.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvRow

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

/-! ### The masks -/

/-- The store invariant's namespace is open at a commit point (`kbIcLaw`'s mask, at a backend opened on the file
`path`). -/
theorem kvsN_cmtMask (path : GoString) :
    (↑srvApi.kvsN : CoPset) ⊆ (⊤ \ ↑(backend.dbNs path)) \ ↑backend.cmtN := by
  intro p hp
  have hk : p ∈ (↑(nroot.@"server_kv_store") : CoPset) := hp
  rw [Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff]
  refine ⟨⟨CoPset.mem_full, fun h' => ?_⟩, fun h' => ?_⟩
  · unfold backend.dbNs at h'
    exact ndot_ne_disjoint nroot (show ("server_kv_store" : String) ≠ "etcdBackendDb" by decide) p
      ⟨hk, nclose_subseteq _ _ p h'⟩
  · exact ndot_ne_disjoint nroot (show ("server_kv_store" : String) ≠ "backend" by decide) p
      ⟨hk, nclose_subseteq (nroot.@"backend") "cmt" p h'⟩

/-- mvcc's namespace is open at a commit point with the store invariant open. -/
theorem mvccN_cmtMask (path : GoString) :
    (↑mvcc.api.mvccN : CoPset) ⊆ ((⊤ \ ↑(backend.dbNs path)) \ ↑backend.cmtN) \ ↑srvApi.kvsN := by
  intro p hp
  have hm : p ∈ (↑(nroot.@"mvcc") : CoPset) := hp
  rw [Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff]
  refine ⟨⟨⟨CoPset.mem_full, fun h' => ?_⟩, fun h' => ?_⟩, fun h' => ?_⟩
  · unfold backend.dbNs at h'
    exact ndot_ne_disjoint nroot (show ("mvcc" : String) ≠ "etcdBackendDb" by decide) p
      ⟨hm, nclose_subseteq _ _ p h'⟩
  · exact ndot_ne_disjoint nroot (show ("mvcc" : String) ≠ "backend" by decide) p
      ⟨hm, nclose_subseteq (nroot.@"backend") "cmt" p h'⟩
  · have h2 := srvApi.kvsN_mvccN p h'
    rw [Iris.Std.LawfulSet.mem_diff] at h2
    exact h2.2 hp

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- (d6 step a3) **The store half of the commit certificate of `S`**: at the published names `nm` of the server's
raft `γ` (the late slot `γw`), with read names `γr` agreeing with them, `S`'s `Key` bucket is mvcc's image of a log
`L` that is the KV model of a committed raft prefix (`kvNx`), compacted at a permitted revision `c` (`crevOk`). -/
def srvIcKV (γ : SrvRaft) (γw : GName) (S : backend.Data) : IProp GF :=
  iprop(∃ (nm : SrvLate) (γr : ReadNames) (L : mvcc.Log) (c : Int) (u : Bool),
    latePub γw nm ∗ ⌜γr.raft.raft = γ ∧ γr.kv = nm.γk ∧ γr.raft.pre = nm.pre ∧ γr.raft.ai0 = nm.ai0⌝ ∗
    srvApi.kvNx γr L ∗ srvApi.crevOk γr c ∗ □ mvcc.api.mvccImage S L c u)

/-- (d6 step a3, 13.10.4 steps 1, 3, 5-7, 9) **The store half of the server's certificate law, unary**: at a
backend `bk` (opened on the file `path`) whose row is published (the flag `γp bk` at `true`, the server's after
`srvRow_publish`), the batch lock's inputs at `S` with the server's row in `Pk` give `srvIcKV` of `S` by an update
at the commit point's mask, which gives the inputs back as they were. The row's quarter of the share is the
`mvccBackend` that `mvccImage_commitE.law` takes; the store's state is `kvsN`'s, every conjunct timeless; mvcc's
`mvccW` and the view are the inputs'. The pending row (the boot, restore and stop windows) is (2b)'s, not here. -/
theorem srvIcKV_law (Hp : mvcc.api.persistent.law (GF := GF)) (Hc : mvcc.api.mvccImage_commitE.law (GF := GF))
    (cl : Cluster) (π : ApplyPhys) (γA' : ApplyNames) (γ : SrvRaft) (γw γl : GName)
    (γp : mvcc.KBReal → GName) (bk : mvcc.KBReal) (Q : w64 → IProp GF) (path : GoString)
    (hns : bk.γB.db.ns = backend.dbNs path) :
    dghostVar (GF := GF) (γp bk) DFrac.discard true ⊢
      □ ∀ (S : backend.Data) (X : backend.VData),
        backend.obsInX bk.γB bk.P (mvcc.api.mvccW bk.gx)
            (batchLockInv γA' (metaTMR cl π bk.γB bk.P (srvRow γ γw γl γp bk) Q)) S X -∗
          |={(⊤ \ ↑bk.γB.db.ns) \ ↑backend.cmtN}=>
            backend.obsInX bk.γB bk.P (mvcc.api.mvccW bk.gx)
              (batchLockInv γA' (metaTMR cl π bk.γB bk.P (srvRow γ γw γl γp bk) Q)) S X ∗
            □ srvIcKV γ γw S := by
  have hK := kvsN_cmtMask path
  have hM := mvccN_cmtMask path
  rw [← hns] at hK hM
  iintro #Ht !> %S %X Ho
  iunfold backend.obsInX at Ho
  icases Ho with ⟨HW, HPk, Hv, Hd, Hh, Hr, Hf⟩
  iunfold batchLockInv at HPk
  icases HPk with ⟨%mm, Hmt, HTM, Htok, Hreg, Hwd⟩
  iunfold metaTMR at HTM
  icases HTM with ⟨Hk, Hrow, HQ⟩
  ihave Hpub := srvRow_pending_excl γ γw γl γp bk $$ [$Ht $Hrow]
  iunfold srvRowPub at Hpub
  icases Hpub with ⟨%nm, %kv, %γm, %γr, %on, %hγ, #Hlp, HrS, #Hi⟩
  iunfold srvImgIr at Hi
  icases Hi with ⟨%hnm, #Hkv, #Hsh⟩
  iunfold srvApi.kvStoreInv at Hkv
  icases Hkv with ⟨#Hm, #Hinv⟩
  iunfold srvShareQ at HrS
  icases HrS with ⟨%Pk'', HmB⟩
  haveI := Hp.1 kv γm
  haveI := fun σ => Hp.2.2.2.2.2.1 γm σ
  iinv Hinv with ⟨%σ, >Hs, >Hst, >Hcr, >Hsl, >Hnl, >#Hnx1, >#Hnx2, >#Hrc, >#Hco⟩ Hclose
  imod Hc _ kv γm σ (1 : Qp).half.half bk Pk'' S X hM $$ [$Hm $Hs $HmB $HW $Hv $Hd $Hf]
    with ⟨Hs, HmB, HW, Hv, Hd, Hf, %-, #-, %u, #Him⟩
  imod Hclose $$ [Hs Hst Hcr Hsl Hnl] with -
  · inext
    iexists σ
    iframe Hs Hst Hcr Hsl Hnl Hnx1 Hnx2 Hrc Hco
  imodintro
  isplitl [HW Hv Hd Hh Hr Hf Hmt Hk HQ HmB Htok Hreg Hwd]
  · iunfold backend.obsInX
    iframe HW Hv Hd Hh Hr Hf
    iunfold batchLockInv
    iexists mm
    iframe Hmt Htok Hreg Hwd
    iunfold metaTMR
    iframe Hk HQ
    iunfold srvRow
    iright
    iframe Ht
    iunfold srvRowPub
    iexists nm, kv, γm, γr, on
    iframe Hlp
    isplitr; · ipureintro; exact hγ
    isplitl [HmB]
    · iunfold srvShareQ
      iexists Pk''
      iexact HmB
    iintro !>
    iunfold srvImgIr
    iframe Hsh
    isplitr; · ipureintro; exact hnm
    iunfold srvApi.kvStoreInv
    iframe Hm Hinv
  iintro !>
  iunfold srvIcKV
  iexists nm, γr, σ.log, σ.crev, u
  iframe Hlp Hnx1 Hco Him
  ipureintro
  exact ⟨hγ, hnm⟩

/-- (d6 step a3) **The store half as `kbIcLaw`** (`kbIcLaw_lift`): at any payload `KB`, the certificate of the
committed data alone. -/
theorem kbIcLaw_srvIcKV (Hp : mvcc.api.persistent.law (GF := GF)) (Hc : mvcc.api.mvccImage_commitE.law (GF := GF))
    (cl : Cluster) (π : ApplyPhys) (γA' : ApplyNames) (γ : SrvRaft) (γw γl : GName)
    (γp : mvcc.KBReal → GName) (bk : mvcc.KBReal) (Q : w64 → IProp GF) (path : GoString)
    (hns : bk.γB.db.ns = backend.dbNs path) (KB : backend.Data → backend.Data → IProp GF) :
    dghostVar (GF := GF) (γp bk) DFrac.discard true ⊢
      backend.kbIcLaw bk.γB bk.P (mvcc.api.mvccW bk.gx)
        (batchLockInv γA' (metaTMR cl π bk.γB bk.P (srvRow γ γw γl γp bk) Q)) KB
        (fun _ S => srvIcKV γ γw S) := by
  iintro #Ht
  iapply backend.kbIcLaw_lift
  iapply srvIcKV_law Hp Hc cl π γA' γ γw γl γp bk Q path hns $$ Ht

/-- (d6 step a3, 13.10.5 Q2: `ρo` from the published names) **The store half at request names agreeing with the
published ones**: with the slot published at `nm` and `ρo`'s KV and raft names `nm`'s, the certificate gives
`bkImg`'s store conjunct at `ρo` (a committed prefix `A` whose KV model `S`'s `Key` bucket is the image of), at the
store's compaction revision, which is permitted (`bkImg` asks `crevOf ρo.kv A`: not in the store's invariant). -/
theorem srvIcKV_names (γ : SrvRaft) (γw : GName) (nm : SrvLate) (ρo : ReqNames) (S : backend.Data)
    (hρ : ρo.rd.kv = nm.γk ∧ ρo.rd.raft = ⟨γ, nm.pre, nm.ai0⟩) :
    latePub (GF := GF) γw nm ∗ srvIcKV γ γw S ⊢
      ∃ (A : List EntryModel) (c : Int) (u : Bool), srvRLogLb ρo.rd.raft A ∗
        □ mvcc.api.mvccImage S (kvModel ρo.rd.kv A) c u := by
  iintro ⟨#Hp, Hc⟩
  iunfold srvIcKV at Hc
  icases Hc with ⟨%nm', %γr, %L, %c, %u, #Hp', %h, Hnx, -, #Him⟩
  iunfold latePub at Hp Hp'
  icombine Hp Hp' gives %Hag
  obtain ⟨-, he⟩ := Hag
  cases he
  obtain ⟨h1, h2, h3, h4⟩ := h
  iunfold srvApi.kvNx at Hnx
  icases Hnx with ⟨%A, #HA, %hA⟩
  have er : γr.raft = ρo.rd.raft := by
    rw [hρ.2, ← h1, ← h3, ← h4]
  have ek : γr.kv = ρo.rd.kv := by rw [hρ.1, h2]
  rw [← er, ← ek]
  iexists A, c, u
  iframe HA
  rw [hA.1]
  iexact Him

end defs

end EtcdGrove
end Perennial
