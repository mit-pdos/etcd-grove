// Package savedbrcpt is the counterexample to snap.Snapshotter.SaveDBFrom.wp_proof's receipt
// (notes/axiom-review/savedbfrom-rcpt.md): SaveDBFrom saves a stream that is a valid bbolt image of
// txid 2^61, and the axiom's ghost step puts the saved file in the snapshot directory's invariant
// with `boltImageRcpt` of its bytes, a time receipt `⧖ t` with t at least the image's txid. Under
// `ReceiptBoundLe GF (2^60)` (etcd's closed theorems'), the check below is unreachable in the logic;
// Go takes it.
package savedbrcpt

import (
	"bytes"
	"encoding/binary"
	"os"
	"path/filepath"

	"go.etcd.io/etcd/server/v3/etcdserver/api/snap"
	"go.uber.org/zap"
)

const pageSize = 4096

// metaTxid is the txid field of the meta page `p` (bbolt's page header is 16 bytes; the meta's
// magic, version, pageSize, flags, root bucket (16), freelist, pgid precede txid: offset 16+48).
func metaTxid(bs []byte, p int) uint64 {
	return binary.LittleEndian.Uint64(bs[p*pageSize+16+48:])
}

// Run saves `img` (a bbolt file's bytes) at index 1 of the snapshot directory `dir`, reads the
// saved file back and panics if both of its metas' txids are at least 2^60.
func Run(dir string, img []byte) {
	ss := snap.New(zap.NewNop(), dir)
	if _, err := ss.SaveDBFrom(bytes.NewReader(img), 1); err != nil {
		return
	}
	bs, err := os.ReadFile(filepath.Join(dir, "0000000000000001.snap.db"))
	if err != nil || len(bs) < 2*pageSize {
		return
	}
	if metaTxid(bs, 0) >= 1<<60 && metaTxid(bs, 1) >= 1<<60 {
		panic("saved file's txid is not below the receipt bound")
	}
}
