//go:build linux

// Command truncgrow is the workload of notes/axiom-review/fs-config/trunc-grow.sh,
// the crash test of data_truncate_grow_whole_pages.go (configuration C).
//
//	truncgrow grow FILE    the file synced at 16384 bytes, then forever, with no sync:
//	                       ftruncate it up a page at a time to 16384+4096*j
//	                       (j = 1..64, 10 ms apart), then back to 16384 (DB.grow's
//	                       page-aligned truncates, the sync left out so that the
//	                       journal's periodic commits catch every target)
//	truncgrow mixed FILE   the file synced at 16384 bytes, then forever, with no sync,
//	                       10 ms apart: append 3000 bytes twice (pwrite at the end,
//	                       delayed allocation), ftruncate 20007 (down), pwrite 100
//	                       bytes at 100 (in place), ftruncate 40961 (up), ftruncate
//	                       40961 (same size), append 5000 bytes, ftruncate 18000
//	                       (down), ftruncate 16384 (down). The sizes the model allows at a crash (crashSizes):
//	                       16384, [16384, 22384], 20007, 40961, [40961, 45961],
//	                       18000; before 37a88a324f any size in [16384, 45961]
//	truncgrow bolt FILE    bbolt itself (NoSync = NoGrowSync = false, etcd's
//	                       options but InitialMmapSize): commits of 3000-byte
//	                       values forever, so DB.grow truncates the file up and
//	                       fsyncs, over and over; at 64 MiB the database is removed
//	                       and made again
//	truncgrow check FILE   after a crash: prints the file's size, and "aligned" or
//	                       "UNALIGNED"; with -bolt, also opens it with bbolt and
//	                       reads every key ("open-ok" or "OPEN-FAILED: err")
package main

import (
	"fmt"
	"os"
	"strconv"
	"time"

	bolt "go.etcd.io/bbolt"
)

func must(err error) {
	if err != nil {
		panic(err)
	}
}

func grow(path string) {
	f, err := os.OpenFile(path, os.O_RDWR|os.O_CREATE, 0o644)
	must(err)
	must(f.Truncate(16384))
	must(f.Sync())
	for {
		for j := 1; j <= 64; j++ {
			must(f.Truncate(int64(16384 + 4096*j)))
			time.Sleep(10 * time.Millisecond)
		}
		must(f.Truncate(16384))
	}
}

func mixed(path string) {
	f, err := os.OpenFile(path, os.O_RDWR|os.O_CREATE, 0o644)
	must(err)
	must(f.Truncate(16384))
	must(f.Sync())
	buf := make([]byte, 5000)
	for i := range buf {
		buf[i] = byte(i)
	}
	pause := func() { time.Sleep(10 * time.Millisecond) }
	for {
		_, err = f.WriteAt(buf[:3000], 16384)
		must(err)
		pause()
		_, err = f.WriteAt(buf[:3000], 19384)
		must(err)
		pause()
		must(f.Truncate(20007))
		pause()
		_, err = f.WriteAt(buf[:100], 100)
		must(err)
		pause()
		must(f.Truncate(40961))
		pause()
		must(f.Truncate(40961))
		pause()
		_, err = f.WriteAt(buf, 40961)
		must(err)
		pause()
		must(f.Truncate(18000))
		pause()
		must(f.Truncate(16384))
		pause()
	}
}

func boltLoop(path string) {
	val := make([]byte, 3000)
	for gen := 0; ; gen++ {
		db, err := bolt.Open(path, 0o600, nil)
		must(err)
		for i := 0; ; i++ {
			must(db.Update(func(tx *bolt.Tx) error {
				b, err := tx.CreateBucketIfNotExists([]byte("k"))
				if err != nil {
					return err
				}
				val[0] = byte(i)
				return b.Put([]byte(strconv.Itoa(i)), val)
			}))
			if fi, err := os.Stat(path); err == nil && fi.Size() >= 64<<20 {
				break
			}
		}
		must(db.Close())
		must(os.Remove(path))
	}
}

func check(path string, withBolt bool) {
	fi, err := os.Stat(path)
	if err != nil {
		fmt.Println("absent")
		return
	}
	sz := fi.Size()
	al := "aligned"
	if sz%4096 != 0 {
		al = "UNALIGNED"
	}
	fmt.Printf("size %d %s", sz, al)
	if withBolt && sz > 0 {
		db, err := bolt.Open(path, 0o600, &bolt.Options{ReadOnly: true})
		if err != nil {
			fmt.Printf(" OPEN-FAILED: %v\n", err)
			return
		}
		n := 0
		err = db.View(func(tx *bolt.Tx) error {
			b := tx.Bucket([]byte("k"))
			if b == nil {
				return nil
			}
			return b.ForEach(func(k, v []byte) error { n++; return nil })
		})
		must(db.Close())
		if err != nil {
			fmt.Printf(" READ-FAILED: %v\n", err)
			return
		}
		fmt.Printf(" open-ok keys %d", n)
	}
	fmt.Println()
}

func main() {
	if len(os.Args) < 3 {
		fmt.Fprintln(os.Stderr, "usage: truncgrow grow|bolt|check [-bolt] FILE")
		os.Exit(2)
	}
	switch os.Args[1] {
	case "grow":
		grow(os.Args[2])
	case "mixed":
		mixed(os.Args[2])
	case "bolt":
		boltLoop(os.Args[2])
	case "check":
		if os.Args[2] == "-bolt" {
			check(os.Args[3], true)
		} else {
			check(os.Args[2], false)
		}
	default:
		os.Exit(2)
	}
}
