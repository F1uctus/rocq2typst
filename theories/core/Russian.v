(*
  Copyright (C) 2026 Ilya I. Nikitin <ilya.i.nikitin@proton.me>
  SPDX-License-Identifier: GPL-3.0-or-later

  Optional Russian notation for all dictionaries. Load with
  From Typst.Core Require Import Russian. before running RenderTypst.
*)

From elpi Require Import elpi.
From Typst.Core Require Import Core.

Elpi Accumulate typst.db lp:{{
:before "style.default"
style "qual-trig"     "op(\"ВТ\")({}, {})".
:before "style.default"
style "cse-where"     "\"где\"".
:before "style.default"
style "cse-def"       "{} = {}".
:before "style.default"
style "case-if"       "{} \"если\" {}".
:before "style.default"
style "case-else"     "{} \"иначе\"".
:before "style.default"
style "case-at"       "{} \"при\" {} = {}".
:before "style.default"
style "continuous"    "op(\"непр.\")({})".
:before "style.default"
style "continuous-at" "{} \"непр. в\" {}".
}}.
