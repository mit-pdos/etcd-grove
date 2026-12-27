// fieldsdiff REAL MODEL: the struct types of the Go package in the directory MODEL whose fields differ
// from those of the same type in REAL (order, name, type as written, embedded or not), and the ones that
// REAL does not declare. One line each, tab-separated: the type, the kind of difference (with `-bare` if
// the model's struct has no unexported or blank field), and the fields. Used by
// etc/model-fields-check.py, which says why it matters.
package main

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/build"
	"go/parser"
	"go/printer"
	"go/token"
	"log"
	"os"
	"path/filepath"
	"slices"
	"strings"
)

type field struct {
	name, typ string
	embedded  bool
}

func (f field) String() string {
	if f.embedded {
		return "(" + f.typ + ")"
	}
	return f.name + " " + f.typ
}

func text(fs *token.FileSet, n ast.Node) string {
	var b bytes.Buffer
	if err := printer.Fprint(&b, fs, n); err != nil {
		log.Fatal(err)
	}
	return strings.Join(strings.Fields(b.String()), " ")
}

// embeddedName is the name of the field that embedding the type e declares.
func embeddedName(e ast.Expr) string {
	switch e := e.(type) {
	case *ast.Ident:
		return e.Name
	case *ast.StarExpr:
		return embeddedName(e.X)
	case *ast.SelectorExpr:
		return e.Sel.Name
	case *ast.IndexExpr:
		return embeddedName(e.X)
	case *ast.IndexListExpr:
		return embeddedName(e.X)
	}
	log.Fatalf("embedded field of an unexpected form: %T", e)
	return ""
}

// structs gives the struct types that the files of dir built for linux/amd64 declare at package level.
func structs(dir string) map[string][]field {
	ctx := build.Default
	ctx.GOOS, ctx.GOARCH = "linux", "amd64"
	out := map[string][]field{}
	files, err := filepath.Glob(filepath.Join(dir, "*.go"))
	if err != nil {
		log.Fatal(err)
	}
	if len(files) == 0 {
		log.Fatalf("no Go file in %s", dir)
	}
	fs := token.NewFileSet()
	for _, f := range files {
		if strings.HasSuffix(f, "_test.go") {
			continue
		}
		if ok, err := ctx.MatchFile(dir, filepath.Base(f)); err != nil {
			log.Fatal(err)
		} else if !ok {
			continue
		}
		p, err := parser.ParseFile(fs, f, nil, 0)
		if err != nil {
			log.Fatal(err)
		}
		for _, d := range p.Decls {
			g, ok := d.(*ast.GenDecl)
			if !ok || g.Tok != token.TYPE {
				continue
			}
			for _, s := range g.Specs {
				t := s.(*ast.TypeSpec)
				st, ok := t.Type.(*ast.StructType)
				if !ok {
					continue
				}
				l := []field{}
				for _, x := range st.Fields.List {
					ty := text(fs, x.Type)
					if len(x.Names) == 0 {
						l = append(l, field{embeddedName(x.Type), ty, true})
					}
					for _, n := range x.Names {
						l = append(l, field{n.Name, ty, false})
					}
				}
				out[t.Name.Name] = l
			}
		}
	}
	return out
}

func exported(l []field) []field {
	out := []field{}
	for _, f := range l {
		if ast.IsExported(f.name) {
			out = append(out, f)
		}
	}
	return out
}

// bare marks the fields of a struct whose reading by reflection never gets stuck: no field of it is
// unexported or blank.
func bare(l []field) string {
	if len(exported(l)) == len(l) {
		return "-bare"
	}
	return ""
}

func show(l []field) string {
	s := []string{}
	for _, f := range l {
		s = append(s, f.String())
	}
	return "{" + strings.Join(s, "; ") + "}"
}

func main() {
	log.SetFlags(0)
	log.SetPrefix("fieldsdiff: ")
	if len(os.Args) != 3 {
		log.Fatal("usage: fieldsdiff REAL MODEL")
	}
	real, model := structs(os.Args[1]), structs(os.Args[2])
	names := []string{}
	for n := range model {
		names = append(names, n)
	}
	slices.Sort(names)
	for _, n := range names {
		m := model[n]
		r, ok := real[n]
		switch {
		case !ok:
			fmt.Printf("%s\tadded\t%s\n", n, show(m))
		case !slices.Equal(exported(r), exported(m)):
			fmt.Printf("%s\texported%s\treal %s, model %s\n", n, bare(m), show(r), show(m))
		case !slices.Equal(r, m):
			fmt.Printf("%s\tprivate%s\treal %s, model %s\n", n, bare(m), show(r), show(m))
		}
	}
	fmt.Printf("#\t%d\n", len(model))
}
