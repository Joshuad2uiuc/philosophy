"""Navigation tests and end-to-end proof reuse checks on the Lean inventory."""
import json
import unittest

from proof_trace import INVENTORY, declarations, resolve, route


class TraceTests(unittest.TestCase):
    rows = {
        "A.q": {"bodyUses": ["A.p", "B.p"], "typeUses": ["A.r"]},
        "A.p": {"bodyUses": ["A.q", "B.p"]},
        "B.p": {"bodyUses": ["B.end", "Other"]},
        "B.end": {"bodyUses": []},
        "A.r": {"bodyUses": []},
    }

    def test_exact_or_unique_suffix(self):
        self.assertEqual(resolve(self.rows, "q"), "A.q")
        self.assertEqual(resolve(self.rows, "A.p"), "A.p")
        with self.assertRaisesRegex(ValueError, "matches"):
            resolve(self.rows, "p")
        with self.assertRaisesRegex(ValueError, "Unknown"):
            resolve(self.rows, "missing")

    def test_shortest_path_ignores_types_and_handles_cycles(self):
        self.assertEqual(route(self.rows, "A.q", "B.end"), ["A.q", "B.p", "B.end"])
        self.assertEqual(route(self.rows, "A.q", "A.r"), [])
        self.assertEqual(route(self.rows, "A.q", "A.q"), ["A.q"])


@unittest.skipUnless(INVENTORY.is_file(), "Run Tools/Inventory.lean first")
class CompositionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = declarations()

    def assert_reuse(self, start, *targets):
        start = resolve(self.rows, start)
        for target in targets:
            with self.subTest(start=start, target=target):
                self.assertTrue(route(self.rows, start, resolve(self.rows, target)))

    def test_later_papers_consume_the_earlier_derivations(self):
        self.assert_reuse("Lewis.half_then_two_thirds", "Elga.restriction")
        self.assert_reuse("Pust.three_policies", "Elga.one_third", "Lewis.half_then_two_thirds",
                          "Pust.two_halves_require_revision")
        self.assert_reuse("SleepingBeauty.live_divergence", "Pust.three_policies",
                          "SleepingBeauty.Reconstruction.lewis")

    def test_the_comparisons_use_both_sides(self):
        self.assert_reuse("Liar.derivation_sound", "Liar.Reconstruction.sound_without_detach",
                          "Liar.lp_table_iff")
        self.assert_reuse("FixedModels.persistent_representation", "Incompatibility.Reconstruction.cut",
                          "Reasons.conservative")
        self.assert_reuse("FixedModels.no_fixed_support", "Context.support_of_discharge",
                          "Reasons.Toy.contrasts")

    def test_both_studies_use_the_scott_proofs(self):
        for shared, existence in [
            ("positive_possible", "Reconstruction.t1"),
            ("point_essence", "Reconstruction.point_essence"),
            ("ne_iff", "Reconstruction.ne_iff"),
            ("diagonal", "Reconstruction.diagonal"),
            ("godlike_essence", "Exchange.essence"),
        ]:
            self.assert_reuse("Ontological.ScottKB." + shared, "Logic.Scott." + shared)
            self.assert_reuse("Existence." + existence, "Logic.Scott." + shared)

    def test_observation_criteria_and_their_restrictions(self):
        clients = {
            "descends_iff": ["Chariot.Reconstruction.designation_iff",
                             "ConsequenceArgument.Reconstruction.Levels.descends_iff_constant"],
            "descends_iff_preserved": ["Dream.Reconstruction.test_criterion",
                                       "MultipleRealizability.Reconstruction.disjunction_iff",
                                       "ExperienceMachine.Reconstruction.trace_criterion"],
            "descends_on_iff": ["Mary.Reconstruction.physical_copy_iff"],
            "recovers_iff": ["TwinEarth.Reconstruction.decoder_iff", "Fission.Comparison.policy",
                             "FreeSpeech.Reconstruction.answer_iff", "Bulgakov.recovery_iff",
                             "UnrealityOfTime.Reconstruction.index_criterion",
                             "SenseCertainty.Reconstruction.record_test", "TheGiven.Revision.discrimination"],
            "recovers_iff_of_surjective": ["Bat.Reconstruction.decoder_criterion"],
        }
        for result, studies in clients.items():
            for study in studies:
                self.assert_reuse(study, "Logic.Observation." + result)

    def test_studies_use_the_closure_matching_their_path_rules(self):
        clients = {
            "directed": [
                "Apperception.Revision.original", "ChildAtTheWell.Reconstruction.cultivation",
                "Conceivability.Comparison.round_trip", "Luminosity.Reconstruction.exact_scope",
                "Naming.Reconstruction.reach_test", "Ontological.ScottKB.Frames.connected_iff",
                "RealDistinction.Reconstruction.closed_path", "SkepticalTrilemma.Reconstruction.join",
            ],
            "from_head": ["ChineseRoom.Reconstruction.along", "SecondWay.Reconstruction.join_routes"],
            "nonempty": [
                "Chariot.Exchange.carries", "Fission.Revision.extend_path",
                "Fission.Reconstruction.transitive", "Preemption.Reconstruction.first_edge",
            ],
            "reversible": [
                "Analyticity.Reconstruction.sound", "Apperception.Reconstruction.carry",
                "InformativeIdentity.Exchange.along", "MemoryIdentity.Reconstruction.smallest",
            ],
        }
        for rule, studies in clients.items():
            for study in studies:
                self.assert_reuse(study, "Logic.Paths." + rule)

    def test_dependency_inside_a_simp_lemma(self):
        self.assert_reuse("SleepingBeauty.Revision.actual_only",
                          "SleepingBeauty.Comparison.single_answer")

    def test_one_export_per_resolved_name(self):
        entries = json.loads(INVENTORY.read_text())["declarations"]
        self.assertEqual(len(entries), len(self.rows))

    def test_generated_enum_lemma_stays_in_replay_only(self):
        name = resolve(self.rows, "Reasons.Toy.Atom.ofNat_ctorIdx")
        self.assertEqual(self.rows[name]["kind"], "theorem")
        self.assertTrue(self.rows[name]["generated"])


if __name__ == "__main__":
    unittest.main()
