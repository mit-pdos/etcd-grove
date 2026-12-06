// Package savedbwriteto (notes/axiom-review/savedbfrom-tform.md, F1): SaveDBFrom of a reader whose
// Read keeps any stream contract but which has a WriteTo method, which io.Copy calls in place of
// Read (go1.27.3 io/io.go:410). Each test passes when the function panics (or returns n < 0).
package savedbwriteto

import (
	"io"
	"os"
	"path/filepath"

	"go.etcd.io/etcd/server/v3/etcdserver/api/snap"
	"go.uber.org/zap"
)

// Panicky's Read never returns (it reports an error); its WriteTo panics.
type Panicky struct{}

func (Panicky) Read(p []byte) (int, error)         { return 0, io.ErrUnexpectedEOF }
func (Panicky) WriteTo(w io.Writer) (int64, error) { panic("WriteTo called by SaveDBFrom") }

// Writer's Read returns EOF at once (an empty stream); its WriteTo writes img.
type Writer struct{ img []byte }

func (Writer) Read(p []byte) (int, error) { return 0, io.EOF }
func (w Writer) WriteTo(dst io.Writer) (int64, error) {
	n, err := dst.Write(w.img)
	return int64(n), err
}

func RunPanic(dir string) {
	ss := snap.New(zap.NewNop(), dir)
	ss.SaveDBFrom(Panicky{}, 1)
}

// RunEmpty saves the empty stream; panics if the saved file is not empty.
func RunEmpty(dir string, img []byte) {
	ss := snap.New(zap.NewNop(), dir)
	if _, err := ss.SaveDBFrom(Writer{img}, 1); err != nil {
		return
	}
	bs, err := os.ReadFile(filepath.Join(dir, "0000000000000001.snap.db"))
	if err != nil {
		return
	}
	if len(bs) != 0 {
		panic("saved file is not the empty stream")
	}
}

// Neg's Read never returns EOF; its WriteTo reports -1 bytes and no error.
type Neg struct{}

func (Neg) Read(p []byte) (int, error)         { return 0, io.ErrUnexpectedEOF }
func (Neg) WriteTo(w io.Writer) (int64, error) { return -1, nil }

func RunNeg(dir string) {
	ss := snap.New(zap.NewNop(), dir)
	n, err := ss.SaveDBFrom(Neg{}, 1)
	if err == nil && n < 0 {
		panic("SaveDBFrom succeeded with a negative count")
	}
}
