(lang dune 3.21)
(name rocq2typst)
(version 0.2.1)
(using rocq 0.11)

(generate_opam_files true)

(license GPL-3.0-or-later)
(authors "Ilya I. Nikitin <ilya.i.nikitin@proton.me>")
(maintainers "Ilya I. Nikitin <ilya.i.nikitin@proton.me>")
(source (github F1uctus/rocq2typst))

(package
 (name rocq2typst)
 (synopsis "Rendering of Rocq statements as Typst mathematical markup")
 (depends
  (rocq-core (and (>= 9.3) (< 9.4~)))
  (rocq-elpi (>= 3.5.1))))
