/-
**The chunks `checkStream`'s `GetStream` received, at the view** (#101 item 7). Lean-first (no Rocq counterpart).

Every chunk `GetStreamToGetResponse` merged came with the view entry's content (`etcdRangeStreamDnV`): the request
(`γs.up`'s first element, the stream's `upAt`), the chunks before it (`γs.down`'s lower bound, which the earlier
chunks' indices make the list received: `lb_idx_eq`) and a read `sv` of a prefix of the cluster's log (`γk.rlog`).
All the reads' logs are prefixes of one another, so at the request's positive revision they read one state `S`
(`one_chunk`, at the first chunk's log); the chunks are then the stream's at `S` (`chunks_collect`), and the merge,
which has a header, is the whole range at `S` (`chunks_merge`, `stream_merged`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.StreamCmp
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S2Interim

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode etcd_dist EtcdPb go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [GoLocalContext] [go.Semantics]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **A chunk `GetStream` received at position `j`** (`kv.GetStream`'s fact `getStreamF` at the view entry's
content): its message, carrying `c`, the `j`th of the stream's down list, with the entry's content. -/
def chunkF (γk : KVNames) (γs : StreamNames) (j : Nat) (c : RangeRespC) : IProp GF :=
  iprop(∃ m : RangeStreamRespC, ⌜m.resp = some c⌝ ∗ monoListIdxOwn γs.down j m ∗
    etcdRangeStreamDnUV γk γs j m)

instance chunkF_persistent (γk : KVNames) (γs : StreamNames) (j : Nat) (c : RangeRespC) :
    Persistent (chunkF (GF := GF) γk γs j c) := by
  unfold chunkF; infer_instance

/-- Induction on a list from its end. -/
theorem snoc_induction {α : Type} {motive : List α → Prop} (nil : motive [])
    (append_singleton : ∀ (l : List α) (x : α), motive l → motive (l ++ [x])) (l : List α) : motive l := by
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact nil
  | cons x t ih => rw [List.reverse_cons]; exact append_singleton _ _ ih

/-- A lower bound of the length of `ms` that holds each element of `ms` at its index is `ms`. -/
theorem lb_idx_eq (γ : GName) : ∀ (ms L : List RangeStreamRespC), L.length = ms.length →
    ⊢ monoListLbOwn (GF := GF) γ L -∗ ([∗list] i ↦ x ∈ ms, monoListIdxOwn γ i x) -∗ ⌜L = ms⌝ := by
  intro ms
  induction ms using snoc_induction with
  | nil =>
    intro L hL
    iintro - -
    ipureintro
    exact List.eq_nil_of_length_eq_zero (by simpa using hL)
  | append_singleton ms x ih =>
    intro L hL
    iintro #HL #Hms
    have hne : L ≠ [] := by intro h; subst h; simp at hL
    obtain ⟨L', y, rfl⟩ : ∃ L' y, L = L' ++ [y] :=
      ⟨L.dropLast, L.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
    simp only [List.length_append, List.length_singleton] at hL
    have hL' : L'.length = ms.length := by omega
    ihave #HL' := monoListLbOwn_le L' (List.prefix_append _ _) $$ HL
    ihave Hb := BigSepL.bigSepL_snoc.1 $$ Hms
    icases Hb with ⟨#Hms', #Hx⟩
    ihave %H1 := ih L' hL' $$ HL' Hms'
    ihave %H2 := mono_list_lb_idx_lookup γ (L' ++ [y]) ms.length x (by simp; omega) $$ HL Hx
    ipureintro
    subst H1
    simp at H2
    rw [H2]

/-- **One chunk is the stream's at the state `S`** (see the file header): `S` the state at the request's revision
of a model of a prefix `A0` of the cluster's log. -/
theorem one_chunk (γk : KVNames) (γs : StreamNames) (o : OpFull) (rev : w64) (A0 : List EntryModel)
    (hx : rstream.exactOrd o) (hrev : o.base.rev = rev) (hr : 0 < sint.Z rev)
    (hA0 : sint.nat rev < (kvModel γk A0).length)
    (ms : List RangeStreamRespC) (m : RangeStreamRespC) :
    ⊢ monoListIdxOwn (GF := GF) γs.up 0 o -∗ monoListLbOwn γk.rlog A0 -∗
      ([∗list] i ↦ x ∈ ms, monoListIdxOwn γs.down i x) -∗
      etcdRangeStreamDnV γk γs ms.length m -∗
      ⌜∃ (c : RangeChunkM) (cid mid : w64) (sv : RangeRead),
        sv.st = mvcc.stateAt (kvModel γk A0) (sint.nat rev) ∧ rangeChunkMsgOk c cid mid m ∧
        rangeChunkAt o sv (rsKvsLen ms) c⌝ := by
  iintro #Hup #HA0 #Hms #Hdn
  iunfold etcdRangeStreamDnV at Hdn
  icases Hdn with ⟨%o', %L, %A, %sv, %c, %cid, %mid, #Hup', #HL, #HA, %Hp⟩
  obtain ⟨hlen, hok, -, hlog, -, h2, h63, hch, hrevle, hrv, hex⟩ := Hp
  ihave %Ho := mono_list_idx_agree γs.up 0 o o' $$ Hup Hup'
  subst Ho
  ihave %HAc := mono_list_lb_valid γk.rlog A0 A $$ HA0 HA
  ihave %HLe := lb_idx_eq γs.down ms L hlen $$ HL Hms
  subst HLe
  ipureintro
  have hhdr : sint.Z sv.hdr = (sv.log.length : Int) - 1 := by unfold RangeRead.hdr; word
  have hn : ((sint.nat rev : Nat) : Int) = sint.Z rev := by unfold sint.nat; word
  have hlt : sint.nat rev < sv.log.length := by
    rw [hrev] at hrevle
    omega
  have hrv' : sv.rv = sint.nat rev := by
    rw [hrv, hrev]; unfold mvcc.rangeRev
    simp only [show ¬ sint.Z rev ≤ 0 by omega, ↓reduceIte]
  have hst : sv.st = mvcc.stateAt (kvModel γk A0) (sint.nat rev) := by
    unfold RangeRead.st
    rw [hrv', hlog]
    rw [hlog] at hlt
    exact stateAt_cmp (by
      rcases HAc with h | h
      · exact Or.inr (kvModel_prefix γk _ _ h)
      · exact Or.inl (kvModel_prefix γk _ _ h)) _ hlt hA0
  have hexact : rangeExact o sv := ⟨hx, by rw [hrev]; omega, by
    unfold RangeRead.st; exact rangeIn_stateAt_lt _ _ _ hch⟩
  exact ⟨c, cid, mid, sv, hst, hok, (hex hexact).2⟩

/-- **The chunks received are the stream's at `S`** (see the file header). -/
theorem chunks_collect (γk : KVNames) (γs : StreamNames) (o : OpFull) (rev : w64) (A0 : List EntryModel)
    (hx : rstream.exactOrd o) (hrev : o.base.rev = rev) (hr : 0 < sint.Z rev)
    (hA0 : sint.nat rev < (kvModel γk A0).length) : ∀ cs : List RangeRespC,
    ⊢ monoListIdxOwn (GF := GF) γs.up 0 o -∗ monoListLbOwn γk.rlog A0 -∗
      ([∗list] j ↦ c ∈ cs, chunkF γk γs j c) -∗ |={⊤}=>
      ∃ ms : List RangeStreamRespC, ([∗list] i ↦ x ∈ ms, monoListIdxOwn γs.down i x) ∗
        ⌜ms.map (fun m => m.resp.getD rangeRespEmpty) = cs ∧
          ∀ (j : Nat) (m : RangeStreamRespC), ms[j]? = some m →
            ∃ (c : RangeChunkM) (cid mid : w64) (sv : RangeRead),
              sv.st = mvcc.stateAt (kvModel γk A0) (sint.nat rev) ∧ rangeChunkMsgOk c cid mid m ∧
              rangeChunkAt o sv (rsKvsLen (ms.take j)) c⌝ := by
  intro cs
  induction cs using snoc_induction with
  | nil =>
    iintro - - -
    imodintro
    iexists []
    isplitr
    · iapply BigSepL.bigSepL_nil.2; itrivial
    ipureintro
    exact ⟨rfl, fun j m h => by simp at h⟩
  | append_singleton cs c ih =>
    iintro #Hup #HA0 Hcs
    ihave Hb := BigSepL.bigSepL_snoc.1 $$ Hcs
    icases Hb with ⟨Hcs, #Hc⟩
    ihave Hih := ih $$ Hup HA0 Hcs
    imod Hih with ⟨%ms, #Hms, %Hp⟩
    obtain ⟨hmap, hall⟩ := Hp
    have hlen : ms.length = cs.length := by rw [← hmap, List.length_map]
    iunfold chunkF at Hc
    icases Hc with ⟨%m, %Hmc, #Hidx, #Hdu⟩
    iunfold etcdRangeStreamDnUV at Hdu
    ihave Hd : iprop(|={⊤}=> etcdRangeStreamDnV γk γs cs.length m) $$ [Hdu]
    · iexact Hdu
    imod Hd with #Hdn
    ihave #Hidx' : monoListIdxOwn γs.down ms.length m $$ [Hidx]
    · rw [hlen]; iexact Hidx
    ihave #Hdn' : etcdRangeStreamDnV γk γs ms.length m $$ [Hdn]
    · rw [hlen]; iexact Hdn
    ihave %Hone := one_chunk γk γs o rev A0 hx hrev hr hA0 ms m $$ Hup HA0 Hms Hdn'
    imodintro
    iexists ms ++ [m]
    isplitl
    · iapply BigSepL.bigSepL_snoc.2
      iframe #
    ipureintro
    refine ⟨by simp [hmap, Hmc], ?_⟩
    intro j m' hj
    rcases Nat.lt_trichotomy j ms.length with h | h | h
    · rw [List.getElem?_append_left h] at hj
      rw [List.take_append_of_le_length (Nat.le_of_lt h)]
      exact hall j m' hj
    · subst h
      simp at hj
      subst hj
      simpa using Hone
    · rw [List.getElem?_eq_none (by simp; omega)] at hj
      cases hj

/-- **The merge of the chunks received is the whole range at a read of the cluster's log** (see the file header):
when it has a header. -/
theorem stream_merged (γk : KVNames) (γs : StreamNames) (o : OpFull) (rev : w64)
    (hx : rstream.exactOrd o) (hco : o.base.countOnly = false) (hrev : o.base.rev = rev) (hr : 0 < sint.Z rev)
    (cs : List RangeRespC) (hh : (cs.foldl rangeRespMergeC rangeRespEmpty).header ≠ none) :
    ⊢ monoListIdxOwn (GF := GF) γs.up 0 o -∗ ([∗list] j ↦ c ∈ cs, chunkF γk γs j c) -∗ |={⊤}=>
      ∃ (A0 : List EntryModel) (sv : RangeRead), monoListLbOwn γk.rlog A0 ∗
        ⌜sv.log = kvModel γk A0 ∧ mvcc.logCh sv.log < 2 ^ 62 ∧
          sv.rv = sint.nat (mvcc.rangeRev sv.hdr o.base.rev) ∧ sint.nat rev < sv.log.length ∧
          (cs.foldl rangeRespMergeC rangeRespEmpty).kvs.map kvOfC =
            (rstream.streamKvs o sv.st).take (rstream.streamLen o sv.st) ∧
          (cs.foldl rangeRespMergeC rangeRespEmpty).count = txn.srvCount o sv.st true ∧
          (cs.foldl rangeRespMergeC rangeRespEmpty).more = txn.srvMore o (rangeIn sv.st o) ∧
          rangeRespUfValid (cs.foldl rangeRespMergeC rangeRespEmpty)⌝ := by
  iintro #Hup #Hcs
  obtain ⟨c0, hc0⟩ : ∃ c0, cs[0]? = some c0 := by
    cases cs with
    | nil => exact absurd rfl hh
    | cons x _ => exact ⟨x, rfl⟩
  ihave #H0 := BigSepL.bigSepL_lookup hc0 $$ Hcs
  iunfold chunkF at H0
  icases H0 with ⟨%m0, -, -, #Hdu0⟩
  iunfold etcdRangeStreamDnUV at Hdu0
  ihave Hd : iprop(|={⊤}=> etcdRangeStreamDnV γk γs 0 m0) $$ [Hdu0]
  · iexact Hdu0
  imod Hd with #Hdn
  iunfold etcdRangeStreamDnV at Hdn
  icases Hdn with ⟨%o', %L, %A0, %sv, %c, %cid, %mid, #Hup', -, #HA0, %Hp⟩
  obtain ⟨-, -, -, hlog, -, h2, h63, hch, hrevle, hrv, -⟩ := Hp
  ihave %Ho := mono_list_idx_agree γs.up 0 o o' $$ Hup Hup'
  subst Ho
  have hhdr : sint.Z sv.hdr = (sv.log.length : Int) - 1 := by unfold RangeRead.hdr; word
  have hn : ((sint.nat rev : Nat) : Int) = sint.Z rev := by unfold sint.nat; word
  have hlt : sint.nat rev < sv.log.length := by
    rw [hrev] at hrevle
    omega
  have hrv' : sv.rv = sint.nat rev := by
    rw [hrv, hrev]; unfold mvcc.rangeRev
    simp only [show ¬ sint.Z rev ≤ 0 by omega, ↓reduceIte]
  have hst : sv.st = mvcc.stateAt (kvModel γk A0) (sint.nat rev) := by
    unfold RangeRead.st; rw [hrv', hlog]
  have hA0 : sint.nat rev < (kvModel γk A0).length := by rw [← hlog]; exact hlt
  ihave Hcol := chunks_collect γk γs o rev A0 hx hrev hr hA0 cs $$ Hup HA0 Hcs
  imod Hcol with ⟨%ms, -, %Hp⟩
  obtain ⟨hmap, hall⟩ := Hp
  have hfold : cs.foldl rangeRespMergeC rangeRespEmpty = ms.foldl chunkMerge rangeRespEmpty := by
    rw [← hmap, List.foldl_map]
  have hI := chunks_merge o (sv.st) hco ms [] rangeRespEmpty (chunksInv_nil _ _ _ _) (by
    intro j m h _
    obtain ⟨c, cid, mid, sv', h1, h2, h3⟩ := hall j m (by simpa using h)
    exact ⟨c, cid, mid, sv', by rw [h1, hst], h2, by simpa using h3⟩)
  simp only [List.nil_append] at hI
  rw [← hfold] at hI
  have huf : ufNil (cs.foldl rangeRespMergeC rangeRespEmpty) := by
    rw [hfold]
    refine ufNil_fold ms rangeRespEmpty ufNil_empty ?_
    intro m hm
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨c, cid, mid, -, -, h2, -⟩ := hall j m hj
    exact ⟨c, cid, mid, h2⟩
  obtain ⟨hk, hp, hfin⟩ := hI
  rcases hfin with ⟨h0, -⟩ | ⟨-, hcnt, hmo, hl⟩
  · exact absurd h0 hh
  imodintro
  iexists A0, sv
  iframe HA0
  ipureintro
  refine ⟨hlog, hch, hrv, hlt, ?_, hcnt, hmo, ufNil_valid _ huf⟩
  rw [hk, hp, hl]

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
